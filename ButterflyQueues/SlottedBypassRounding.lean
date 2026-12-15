module
public import ButterflyQueues.SlottedTime
public import ButterflyQueues.BypassFifoNetwork
import all ButterflyQueues.Routing
import all ButterflyQueues.Merge
set_option linter.style.header false
@[expose] public section
noncomputable section
namespace ButterflyQueues.SlottedBypassRounding
open SlottedTime Butterfly

/-- Ceiling to the slot grid. Unlike strict `Clock.next`, this fixes a
packet already at a slot boundary, including an instantaneous local hop. -/
def upper (c : Clock) (t : ℝ) : ℝ := -c.down (-t)

theorem le_upper (c : Clock) (t : ℝ) : t ≤ upper c t := by
  have h := c.down_le (-t)
  dsimp [upper]
  linarith

theorem upper_lt (c : Clock) (t : ℝ) : upper c t < t + c.width := by
  have h := c.lt_down_add_width (-t)
  dsimp [upper]
  linarith

theorem upper_mono (c : Clock) : Monotone (upper c) := by
  intro a b hab
  exact neg_le_neg (c.down_mono (neg_le_neg hab))

@[simp] theorem upper_zero (c : Clock) : upper c 0 = 0 := by simp [upper]

@[simp] theorem upper_add_one (c : Clock) (t : ℝ) : upper c (t + 1) = upper c t + 1 := by
  have h := c.down_add_one (-(t + 1))
  have he : -(t + 1) + 1 = -t := by ring
  rw [he] at h
  dsimp [upper]
  linarith

theorem upper_of_aligned (c : Clock) {t : ℝ} (ht : c.Aligned t) : upper c t = t := by
  obtain ⟨k, rfl⟩ := ht
  have hn : c.Aligned (-((k : ℝ) / c.slots)) := by
    refine ⟨-k, ?_⟩
    simp [neg_div]
  simp [upper, (c.aligned_iff_down _).mp hn]

theorem upper_aligned (c : Clock) (t : ℝ) : c.Aligned (upper c t) := by
  obtain ⟨k, hk⟩ := c.down_aligned (-t)
  refine ⟨-k, ?_⟩
  simp [upper, hk, neg_div]

@[simp] theorem upper_idempotent (c : Clock) (t : ℝ) : upper c (upper c t) = upper c t :=
  upper_of_aligned c (upper_aligned c t)

theorem upper_le_phase_iff (c : Clock) {phase : ℝ} (hp : 0 ≤ phase)
    (hp' : phase < c.width) (a : ℝ) : upper c a ≤ phase ↔ a ≤ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := upper_aligned c a
    have hk' : (k : ℝ) < 1 := by
      apply (div_lt_div_iff_of_pos_right c.slots_pos).mp
      simpa only [← hk] using (lt_of_le_of_lt h hp' : upper c a < 1 / (c.slots : ℝ))
    have hInt : k ≤ 0 := by
      have hOne : k < 1 := by exact_mod_cast hk'
      omega
    apply (le_upper c a).trans
    rw [hk]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hInt) c.slots_pos.le
  · intro ha
    exact ((upper_mono c ha).trans_eq (upper_zero c)).trans hp

/-- The extra population at a transmitting edge consists exactly of its
arrivals since the last slot boundary, not arrivals at a virtual level-zero
queue. This distinction matters after a chain of instantaneous transfers. -/
theorem waiting_for_slot_iff (c : Clock) {phase : ℝ} (hp : 0 ≤ phase)
    (hp' : phase < c.width) (a : ℝ) :
    (a ≤ phase ∧ phase < upper c a) ↔ (0 < a ∧ a ≤ phase) := by
  rw [← not_le, upper_le_phase_iff c hp hp']
  simpa only [not_le] using (and_comm : (a ≤ phase ∧ 0 < a) ↔ (0 < a ∧ a ≤ phase))

/-- Exact population decomposition for one packet at a transmitting edge.
The release assumption follows from the FIFO service recurrence. -/
theorem presence_split (c : Clock) (a departure time : ℝ)
    (hRelease : upper c a ≤ departure) :
    (if a ≤ time ∧ time < departure then (1 : ENNReal) else 0) =
      (if upper c a ≤ time ∧ time < departure then 1 else 0) +
      (if a ≤ time ∧ time < upper c a then 1 else 0) := by
  classical
  by_cases ha : a ≤ time
  · by_cases hu : upper c a ≤ time
    · simp [ha, hu, not_lt.mpr hu]
    · have ht : time < upper c a := lt_of_not_ge hu
      simp [ha, hu, ht, ht.trans_le hRelease]
  · have hu : ¬upper c a ≤ time := fun h => ha ((le_upper c a).trans h)
    simp [ha, hu]

def round (c : Clock) : ArrivalTime → ArrivalTime := WithTop.map (upper c)
@[simp] theorem round_top (c : Clock) : round c ⊤ = ⊤ := rfl
@[simp] theorem round_coe (c : Clock) (t : ℝ) : round c (t : ArrivalTime) = (upper c t : ArrivalTime) := rfl
@[simp] theorem round_zero (c : Clock) : round c 0 = 0 := by
  change ((upper c 0 : ℝ) : ArrivalTime) = 0
  simp

@[simp] theorem round_idempotent (c : Clock) (t : ArrivalTime) :
    round c (round c t) = round c t := by
  induction t using WithTop.recTopCoe with
  | top => rfl
  | coe t => simp

theorem round_mono (c : Clock) : Monotone (round c) := by
  intro a b hab
  induction a using WithTop.recTopCoe with
  | top => simpa only [top_le_iff.mp hab] using (le_refl (round c ⊤))
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact WithTop.coe_le_coe.mpr (upper_mono c (WithTop.coe_le_coe.mp hab))

theorem le_round (c : Clock) (t : ArrivalTime) : t ≤ round c t := by
  induction t using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe t => exact WithTop.coe_le_coe.mpr (le_upper c t)

theorem round_le_add_width (c : Clock) (t : ArrivalTime) :
    round c t ≤ t + (c.width : ArrivalTime) := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    simpa only [round_coe, ← WithTop.coe_add] using
      (WithTop.coe_le_coe.mpr (upper_lt c t).le :
        (upper c t : ArrivalTime) ≤ ((t + c.width : ℝ) : ArrivalTime))

theorem round_max (c : Clock) (a b : ArrivalTime) :
    round c (max a b) = max (round c a) (round c b) := (round_mono c).map_max

@[simp] theorem round_add_one (c : Clock) (t : ArrivalTime) :
    round c (t + 1) = round c t + 1 := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t => simpa only [← WithTop.coe_one, ← WithTop.coe_add, round_coe] using
      congrArg (fun x : ℝ => (x : ArrivalTime)) (upper_add_one c t)

/-- Both physical service durations commute with grid ceiling. -/
theorem round_service (c : Clock) (port : Bool) (a : ℕ → ArrivalTime) (n : ℕ) :
    FifoServiceTimes.departure (BypassFifoNetwork.service port) (round c ∘ a) n =
      round c (FifoServiceTimes.departure (BypassFifoNetwork.service port) a n) := by
  have hadd (t : ArrivalTime) : round c (t + ((BypassFifoNetwork.service port : ℝ) : ArrivalTime)) =
      round c t + ((BypassFifoNetwork.service port : ℝ) : ArrivalTime) := by
    cases port <;> simp [BypassFifoNetwork.service]
  induction n with
  | zero => simp only [FifoServiceTimes.departure, Function.comp_apply, hadd, round_max, round_zero]
  | succ n ih => simp only [FifoServiceTimes.departure, Function.comp_apply, hadd, round_max, ih]

theorem round_route (c : Clock) (r : ℕ → Bool) (port : Bool) (a : ℕ → ArrivalTime) :
    routedArrivals r port (round c ∘ a) = round c ∘ routedArrivals r port a := by
  classical
  funext n
  simp only [routedArrivals, Function.comp_apply, selectDepartures]
  split <;> simp_all

theorem round_merge (c : Clock) (a b : ℕ → ArrivalTime) (n : ℕ) :
    mergeArrivals (round c ∘ a) (round c ∘ b) n = round c (mergeArrivals a b n) := by
  induction n generalizing a b with
  | zero => exact ((round_mono c).map_min).symm
  | succ n ih =>
    change max (mergeArrivals (round c ∘ arrivalTail a) (round c ∘ b) n)
      (mergeArrivals (round c ∘ a) (round c ∘ arrivalTail b) n) = _
    rw [ih, ih]
    exact (round_max c _ _).symm

theorem round_switch (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime) (port : Bool) (n : ℕ) :
    BypassFifoNetwork.switch r (round c ∘ a) port n =
      round c (BypassFifoNetwork.switch r a port n) := by
  unfold BypassFifoNetwork.switch
  rw [round_route, round_service]

/-- Exact mixed-service batch coupling through every merge and local routing
choice. No positive lower bound on the straight-port service time is used. -/
theorem round_network (c : Clock) (d : ℕ) (r : Routing d) (a : ExternalArrivals d)
    (level : ℕ) (hl : level ≤ d) (v : Address d) (n : ℕ) :
    BypassFifoNetwork.arrivals d r (fun v => round c ∘ a v) level hl v n =
      round c (BypassFifoNetwork.arrivals d r a level hl v n) := by
  induction level generalizing v n with
  | zero => rfl
  | succ level ih =>
    simp only [BypassFifoNetwork.arrivals]
    have hprev (v : Address d) : BypassFifoNetwork.arrivals d r
        (fun v => round c ∘ a v) level (by omega) v =
        round c ∘ BypassFifoNetwork.arrivals d r a level (by omega) v := by
      funext n
      exact ih (by omega) v n
    simp_rw [hprev]
    simp_rw [show ∀ (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime) (port : Bool),
      BypassFifoNetwork.switch marks (round c ∘ arrival) port =
        round c ∘ BypassFifoNetwork.switch marks arrival port
      from fun marks arrival port => funext (round_switch c marks arrival port)]
    exact round_merge c _ _ n

/-- Physical asynchronous arrivals wait for a grid boundary only at a
transmitting port. Straight transfers are not synchronized. -/
def physicalSwitch (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime) (port : Bool) :
    ℕ → ArrivalTime :=
  FifoServiceTimes.departure (BypassFifoNetwork.service port)
    (if port then round c ∘ routedArrivals r port a else routedArrivals r port a)

theorem physical_straight (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime)
    (hOrder : Monotone a) (hStart : 0 ≤ routedArrivals r false a 0) :
    physicalSwitch c r a false = routedArrivals r false a := by
  funext n
  exact FifoServiceTimes.zero_eq _ (routedArrivals_monotone r false a hOrder) hStart n

theorem straight_present_empty (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime)
    (hOrder : Monotone a) (hStart : 0 ≤ routedArrivals r false a 0) (time : ℝ) :
    {n | routedArrivals r false a n ≤ (time : ArrivalTime) ∧
      (time : ArrivalTime) < physicalSwitch c r a false n} = ∅ := by
  rw [physical_straight c r a hOrder hStart]
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun h => h

theorem physical_diagonal (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime) :
    physicalSwitch c r a true = BypassFifoNetwork.switch r (round c ∘ a) true := by
  unfold physicalSwitch BypassFifoNetwork.switch
  rw [round_route]
  rfl

/-- Coarsening commutes even when a switch receives a mixture of grid
departures and unsynchronized packets from zero-service predecessors. -/
theorem round_physicalSwitch (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime)
    (port : Bool) (n : ℕ) :
    round c (physicalSwitch c r a port n) =
      BypassFifoNetwork.switch r (round c ∘ a) port n := by
  unfold physicalSwitch BypassFifoNetwork.switch
  rw [round_route, ← round_service]
  cases port with
  | false => rfl
  | true =>
    congr 1
    funext i
    simp

def physicalArrivals (c : Clock) (d : ℕ) (r : Routing d) (a : ExternalArrivals d) :
    (level : ℕ) → level ≤ d → Address d → ℕ → ArrivalTime
  | 0, _, v => a v
  | level + 1, hl, v =>
      let stage : Fin d := ⟨level, Nat.lt_of_succ_le hl⟩
      let previous := physicalArrivals c d r a level (Nat.le_of_succ_le hl)
      mergeArrivals (physicalSwitch c (r stage v) (previous v) false)
        (physicalSwitch c (r stage (flipBit stage v)) (previous (flipBit stage v)) true)

/-- Exact arrival-rank coupling of the asynchronous mixed network to its
batch version. It does not attach routing choices to fixed packet identities. -/
theorem physical_batch_coupling (c : Clock) (d : ℕ) (r : Routing d) (a : ExternalArrivals d)
    (level : ℕ) (hl : level ≤ d) (v : Address d) (n : ℕ) :
    round c (physicalArrivals c d r a level hl v n) =
      BypassFifoNetwork.arrivals d r (fun v => round c ∘ a v) level hl v n := by
  induction level generalizing v n with
  | zero => rfl
  | succ level ih =>
    simp only [physicalArrivals, BypassFifoNetwork.arrivals]
    rw [← round_merge]
    have he (v : Address d) : round c ∘ physicalArrivals c d r a level (by omega) v =
        BypassFifoNetwork.arrivals d r (fun v => round c ∘ a v) level (by omega) v := by
      funext n
      exact ih (by omega) v n
    have hs (v : Address d) (port : Bool) :
        round c ∘ physicalSwitch c (r ⟨level, by omega⟩ v)
          (physicalArrivals c d r a level (by omega) v) port =
        BypassFifoNetwork.switch (r ⟨level, by omega⟩ v)
          (BypassFifoNetwork.arrivals d r (fun v => round c ∘ a v) level (by omega) v) port := by
      funext i
      rw [Function.comp_apply, round_physicalSwitch, he]
    rw [hs, hs]

/-- Each physical edge's departure stream is the ceiling of the continuous
mixed-service departure stream. The bound is paid once, regardless of depth. -/
theorem diagonal_departures (c : Clock) (d : ℕ) (r : Routing d) (a : ExternalArrivals d)
    (stage : Fin d) (v : Address d) (n : ℕ) :
    physicalSwitch c (r stage v)
        (physicalArrivals c d r a stage.val (Nat.le_of_lt stage.isLt) v) true n =
      round c (BypassFifoNetwork.departures r a (stage, v, true) n) := by
  rw [physical_diagonal]
  have h : round c ∘ physicalArrivals c d r a stage.val (Nat.le_of_lt stage.isLt) v =
      BypassFifoNetwork.arrivals d r (fun v => round c ∘ a v)
        stage.val (Nat.le_of_lt stage.isLt) v := by
    funext i
    exact physical_batch_coupling c d r a _ _ v i
  rw [h]
  have ha : BypassFifoNetwork.arrivals d r (fun v => round c ∘ a v)
      stage.val (Nat.le_of_lt stage.isLt) v =
      round c ∘ BypassFifoNetwork.arrivals d r a stage.val (Nat.le_of_lt stage.isLt) v := by
    funext i
    exact round_network c d r a _ _ v i
  rw [ha, round_switch]
  rfl

theorem diagonal_latency (c : Clock) (d : ℕ) (r : Routing d) (a : ExternalArrivals d)
    (stage : Fin d) (v : Address d) (n : ℕ) :
    BypassFifoNetwork.departures r a (stage, v, true) n ≤
      physicalSwitch c (r stage v)
        (physicalArrivals c d r a stage.val (Nat.le_of_lt stage.isLt) v) true n ∧
    physicalSwitch c (r stage v)
        (physicalArrivals c d r a stage.val (Nat.le_of_lt stage.isLt) v) true n ≤
      BypassFifoNetwork.departures r a (stage, v, true) n + (c.width : ArrivalTime) := by
  rw [diagonal_departures]
  exact ⟨le_round c _, round_le_add_width c _⟩

end ButterflyQueues.SlottedBypassRounding
