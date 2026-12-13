module
public import ButterflyQueues.FifoNetwork
import all ButterflyQueues.Routing
import all ButterflyQueues.Merge
public import ButterflyQueues.FifoPrefixAccounting
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
set_option linter.style.header false
@[expose] public section
noncomputable section
namespace ButterflyQueues.SlottedTime

/-- There are `slots` slots in each unit of service time. -/
structure Clock where
  slots : ℕ
  positive : 0 < slots

def Clock.width (c : Clock) : ℝ := 1 / c.slots

def Clock.down (c : Clock) (t : ℝ) : ℝ := (⌊(c.slots : ℝ) * t⌋ : ℝ) / c.slots

 theorem Clock.slots_pos (c : Clock) : (0 : ℝ) < c.slots := by exact_mod_cast c.positive
 theorem Clock.width_pos (c : Clock) : 0 < c.width := by
  exact one_div_pos.mpr c.slots_pos
 theorem Clock.down_le (c : Clock) (t : ℝ) : c.down t ≤ t := by
  unfold down
  exact (div_le_iff₀ c.slots_pos).mpr (by simpa [mul_comm] using Int.floor_le ((c.slots : ℝ) * t))
 theorem Clock.lt_down_add_width (c : Clock) (t : ℝ) : t < c.down t + c.width := by
  have h := Int.lt_floor_add_one ((c.slots : ℝ) * t)
  unfold down width
  rw [← add_div]
  exact (lt_div_iff₀ c.slots_pos).mpr (by simpa [mul_comm] using h)
 theorem Clock.down_mono (c : Clock) : Monotone c.down := by
  intro a b hab
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_left hab (le_of_lt c.slots_pos)))) (le_of_lt c.slots_pos)
 @[simp] theorem Clock.down_zero (c : Clock) : c.down 0 = 0 := by simp [down]
 @[simp] theorem Clock.down_add_one (c : Clock) (t : ℝ) : c.down (t + 1) = c.down t + 1 := by
  have hn : (c.slots : ℝ) ≠ 0 := ne_of_gt c.slots_pos
  simp only [down, mul_add, mul_one, Int.floor_add_natCast, Int.cast_add, Int.cast_natCast]
  rw [add_div, div_self hn]

/-- Absent events remain absent when arrival times are rounded. -/
def Clock.round (c : Clock) : ArrivalTime → ArrivalTime := WithTop.map c.down
 @[simp] theorem Clock.round_top (c : Clock) : c.round ⊤ = ⊤ := rfl
 @[simp] theorem Clock.round_coe (c : Clock) (t : ℝ) : c.round (t : ArrivalTime) = (c.down t : ArrivalTime) := rfl
 @[simp] theorem Clock.round_zero (c : Clock) : c.round 0 = 0 := by
  change ((c.down 0 : ℝ) : ArrivalTime) = 0
  simp
 theorem Clock.round_mono (c : Clock) : Monotone c.round := by
  intro a b hab
  induction a using WithTop.recTopCoe with
  | top =>
    have hb : b = ⊤ := top_le_iff.mp hab
    subst b
    exact le_rfl
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact WithTop.coe_le_coe.mpr (c.down_mono (WithTop.coe_le_coe.mp hab))
 theorem Clock.round_le (c : Clock) (t : ArrivalTime) : c.round t ≤ t := by
  induction t using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe t => exact WithTop.coe_le_coe.mpr (c.down_le t)
 theorem Clock.round_max (c : Clock) (a b : ArrivalTime) : c.round (max a b) = max (c.round a) (c.round b) :=
  c.round_mono.map_max
 theorem Clock.round_min (c : Clock) (a b : ArrivalTime) : c.round (min a b) = min (c.round a) (c.round b) :=
  c.round_mono.map_min
 @[simp] theorem Clock.round_add_one (c : Clock) (t : ArrivalTime) : c.round (t + 1) = c.round t + 1 := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe t => simpa only [← WithTop.coe_one, ← WithTop.coe_add, round_coe] using
      congrArg (fun x : ℝ => (x : ArrivalTime)) (c.down_add_one t)

/-- The rounded recurrence is ordinary FIFO on a slot grid: its maximum
and its unit service increment both preserve that grid. -/
theorem round_fifo (c : Clock) (a : ℕ → ArrivalTime) (n : ℕ) :
    fifoDepartureTime (c.round ∘ a) n = c.round (fifoDepartureTime a n) := by
  induction n with
  | zero => simp only [fifoDepartureTime_zero, Function.comp_apply,
      c.round_add_one, c.round_max, c.round_zero]
  | succ n ih => simp only [fifoDepartureTime_succ, Function.comp_apply,
      c.round_add_one, c.round_max, ih]

 theorem round_route (c : Clock) (r : ℕ → Bool) (port : Bool) (a : ℕ → ArrivalTime) :
    routedArrivals r port (c.round ∘ a) = c.round ∘ routedArrivals r port a := by
  classical
  funext n
  simp only [routedArrivals, Function.comp_apply, selectDepartures]
  split <;> simp_all

 theorem round_merge (c : Clock) (a b : ℕ → ArrivalTime) (n : ℕ) :
    mergeArrivals (c.round ∘ a) (c.round ∘ b) n = c.round (mergeArrivals a b n) := by
  induction n generalizing a b with
  | zero => exact (c.round_min _ _).symm
  | succ n ih =>
    change max (mergeArrivals (c.round ∘ arrivalTail a) (c.round ∘ b) n)
      (mergeArrivals (c.round ∘ a) (c.round ∘ arrivalTail b) n) =
      c.round (max (mergeArrivals (arrivalTail a) b n) (mergeArrivals a (arrivalTail b) n))
    rw [ih, ih, c.round_max]

 theorem round_switch (c : Clock) (r : ℕ → Bool) (a : ℕ → ArrivalTime) (port : Bool) (n : ℕ) :
    fifoSwitchDepartures r (c.round ∘ a) port n = c.round (fifoSwitchDepartures r a port n) := by
  unfold fifoSwitchDepartures
  rw [round_route, round_fifo]

/-- Slot-rounding commutes with all levels, including shared local routing,
merges, empty streams, and simultaneous events. No distributional assumptions. -/
theorem round_network (c : Clock) (d : ℕ) (r : Butterfly.Routing d)
    (a : Butterfly.ExternalArrivals d) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    Butterfly.fifoArrivals d r (fun v => c.round ∘ a v) level hl v n =
      c.round (Butterfly.fifoArrivals d r a level hl v n) := by
  induction level generalizing v n with
  | zero => rfl
  | succ level ih =>
    simp only [Butterfly.fifoArrivals]
    have hprev (v : Butterfly.Address d) : Butterfly.fifoArrivals d r (fun v => c.round ∘ a v)
        level (by omega) v = c.round ∘ Butterfly.fifoArrivals d r a level (by omega) v := by
      funext n
      exact ih (by omega) v n
    simp_rw [hprev]
    simp_rw [show ∀ (routing : ℕ → Bool) (arrival : ℕ → ArrivalTime) (port : Bool),
      fifoSwitchDepartures routing (c.round ∘ arrival) port = c.round ∘ fifoSwitchDepartures routing arrival port
      from fun routing arrival port => funext (round_switch c routing arrival port)]
    exact round_merge c _ _ n

/-- The real-valued FIFO recurrence used by the concrete stochastic network
is the same recurrence as the top-padded finite-stream API. -/
theorem down_fifo (c : Clock) (a : ℕ → ℝ) (n : ℕ) :
    fifoDeparture (c.down ∘ a) n = c.down (fifoDeparture a n) := by
  apply WithTop.coe_injective
  have h := round_fifo c (fun i => (a i : ArrivalTime)) n
  simpa only [Function.comp_def, Clock.round_coe, fifoDepartureTime_coe] using h

 theorem down_merge (c : Clock) (a b : ℕ → ℝ) (n : ℕ) :
    mergeArrivals (c.down ∘ a) (c.down ∘ b) n = c.down (mergeArrivals a b n) := by
  induction n generalizing a b with
  | zero => exact c.down_mono.map_min.symm
  | succ n ih =>
    change max (mergeArrivals (c.down ∘ arrivalTail a) (c.down ∘ b) n)
      (mergeArrivals (c.down ∘ a) (c.down ∘ arrivalTail b) n) =
      c.down (max (mergeArrivals (arrivalTail a) b n) (mergeArrivals a (arrivalTail b) n))
    rw [ih, ih, c.down_mono.map_max]

 theorem down_departures (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : TailCoupling.Marks d) (v : Butterfly.Address d) (port : Bool) (n : ℕ) :
    FifoLayerAccounting.departures (fun v => c.down ∘ a v) marks v port n =
      c.down (FifoLayerAccounting.departures a marks v port n) := by
  simp only [FifoLayerAccounting.departures, FifoInitialState.empty_eq]
  exact down_fifo c _ n

 theorem down_incoming (c : Clock) {d : ℕ} (stage : Fin d) (a : TailCoupling.Inputs d)
    (marks : TailCoupling.Marks d) (v : Butterfly.Address d) (n : ℕ) :
    FifoLayerAccounting.incoming stage (fun v => c.down ∘ a v) marks v n =
      c.down (FifoLayerAccounting.incoming stage a marks v n) := by
  unfold FifoLayerAccounting.incoming
  have h (v : Butterfly.Address d) (port : Bool) :
      FifoLayerAccounting.departures (fun v => c.down ∘ a v) marks v port =
        c.down ∘ FifoLayerAccounting.departures a marks v port :=
    funext (down_departures c a marks v port)
  rw [h, h]
  exact down_merge c _ _ n

/-- Rounding commutes with the concrete real-time network API already
used in the stationary construction, rather than only an auxiliary model. -/
theorem down_prefix (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    FifoPrefixAccounting.arrivals (fun v => c.down ∘ a v) marks level hl v n =
      c.down (FifoPrefixAccounting.arrivals a marks level hl v n) := by
  induction level generalizing v n with
  | zero => rfl
  | succ level ih =>
    rw [FifoPrefixAccounting.arrivals_succ, FifoPrefixAccounting.arrivals_succ]
    have hprev : FifoPrefixAccounting.arrivals (fun v => c.down ∘ a v) marks level (by omega) =
        fun v => c.down ∘ FifoPrefixAccounting.arrivals a marks level (by omega) v := by
      funext v n
      exact ih (by omega) v n
    rw [hprev]
    exact down_incoming c _ _ _ v n

/-- Stamoulis's advanced-input coupling orders every output cut. -/
theorem advanced_cut (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    FifoPrefixAccounting.arrivals (fun v => c.down ∘ a v) marks level hl v n ≤
      FifoPrefixAccounting.arrivals a marks level hl v n :=
  FifoPrefixAccounting.arrivals_mono _ _ marks (fun v n => c.down_le (a v n)) level hl v n

/-- Conservation plus the advanced departure cut gives the pathwise
population bound. `extra` counts the arrivals moved into the observation
window by rounding. This is the algebra of thesis (5.21)--(5.22). -/
theorem advanced_prefix_population (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (t : ℝ) (level : ℕ) (hl : level ≤ d) (extra : ENNReal)
    (hFinite : FifoLayerAccounting.inputCount (fun v => c.down ∘ a v) t ≠ ⊤)
    (hInput : FifoLayerAccounting.inputCount (fun v => c.down ∘ a v) t ≤
      FifoLayerAccounting.inputCount a t + extra) :
    FifoPrefixAccounting.prefixPopulation (fun v => c.down ∘ a v) marks t level hl ≤
      FifoPrefixAccounting.prefixPopulation a marks t level hl + extra := by
  let early := fun v => c.down ∘ a v
  have he := FifoPrefixAccounting.conservation early marks hInfinite t level hl
  have hc := FifoPrefixAccounting.conservation a marks hInfinite t level hl
  have hOut : FifoLayerAccounting.inputCount (FifoPrefixAccounting.arrivals a marks level hl) t ≤
      FifoLayerAccounting.inputCount (FifoPrefixAccounting.arrivals early marks level hl) t := by
    unfold FifoLayerAccounting.inputCount
    exact Finset.sum_le_sum (fun v _ => PacketCountAccounting.counts_antitone
      (advanced_cut c a marks level hl v) t)
  have hNotTop : FifoLayerAccounting.inputCount
      (FifoPrefixAccounting.arrivals early marks level hl) t ≠ ⊤ := by
    apply ne_top_of_le_ne_top hFinite
    rw [← he]
    exact le_add_of_nonneg_left (by exact zero_le)
  apply ENNReal.le_of_add_le_add_right hNotTop
  calc
    _ = FifoLayerAccounting.inputCount early t := he
    _ ≤ FifoLayerAccounting.inputCount a t + extra := hInput
    _ = (FifoPrefixAccounting.prefixPopulation a marks t level hl +
        FifoLayerAccounting.inputCount (FifoPrefixAccounting.arrivals a marks level hl) t) + extra := by rw [hc]
    _ ≤ (FifoPrefixAccounting.prefixPopulation a marks t level hl +
        FifoLayerAccounting.inputCount (FifoPrefixAccounting.arrivals early marks level hl) t) + extra :=
      add_le_add (add_le_add le_rfl hOut) le_rfl
    _ = _ := by ac_rfl

/-- A time on the common service grid. -/
def Clock.Aligned (c : Clock) (t : ℝ) : Prop := ∃ k : ℤ, t = (k : ℝ) / c.slots

 theorem Clock.down_aligned (c : Clock) (t : ℝ) : c.Aligned (c.down t) := ⟨_, rfl⟩

 theorem Clock.aligned_iff_down (c : Clock) (t : ℝ) : c.Aligned t ↔ c.down t = t := by
  constructor
  · rintro ⟨k, rfl⟩
    have hn : (c.slots : ℝ) ≠ 0 := ne_of_gt c.slots_pos
    simp [down, mul_div_cancel₀ _ hn]
  · intro h
    rw [← h]
    exact c.down_aligned t

 theorem Clock.down_idempotent (c : Clock) (t : ℝ) : c.down (c.down t) = c.down t :=
  (c.aligned_iff_down _).mp (c.down_aligned t)

 theorem Clock.aligned_add_one (c : Clock) {t : ℝ} (ht : c.Aligned t) : c.Aligned (t + 1) := by
  apply (c.aligned_iff_down _).mpr
  rw [c.down_add_one, (c.aligned_iff_down _).mp ht]

/-- Move an external arrival to the next slot boundary. Boundary arrivals
are moved one full slot; for Poisson arrivals deterministic boundaries
have probability zero. This matches the thesis's half-open batching bins. -/
def Clock.next (c : Clock) (t : ℝ) : ℝ := c.down t + c.width

 theorem Clock.lt_next (c : Clock) (t : ℝ) : t < c.next t := c.lt_down_add_width t
 theorem Clock.next_le_add_width (c : Clock) (t : ℝ) : c.next t ≤ t + c.width :=
  add_le_add (c.down_le t) le_rfl
 theorem Clock.next_mono (c : Clock) : Monotone c.next := by
  intro a b hab
  exact add_le_add (c.down_mono hab) le_rfl
 theorem Clock.next_aligned (c : Clock) (t : ℝ) : c.Aligned (c.next t) := by
  refine ⟨⌊(c.slots : ℝ) * t⌋ + 1, ?_⟩
  simp only [next, down, width, Int.cast_add, Int.cast_one]
  ring

/-- Real FIFO on grid-aligned releases begins and ends service on the
same grid. Unit service is compatible precisely because `slots` is integral. -/
theorem fifo_aligned (c : Clock) (a : ℕ → ℝ) (ha : ∀ n, c.Aligned (a n)) (n : ℕ) :
    c.Aligned (fifoDeparture a n) := by
  apply (c.aligned_iff_down _).mpr
  rw [← down_fifo]
  have h : c.down ∘ a = a := funext (fun n => (c.aligned_iff_down _).mp (ha n))
  rw [h]

/-- In the coupled concrete finite-start network all slotted releases are
obtained by rounding external arrivals only; downstream FIFO dynamics need
no extra waiting because they remain on the common grid. -/
def slottedInputs (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d) : TailCoupling.Inputs d :=
  fun v => c.next ∘ a v

 theorem slotted_prefix_aligned (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    c.Aligned (FifoPrefixAccounting.arrivals (slottedInputs c a) marks level hl v n) := by
  apply (c.aligned_iff_down _).mpr
  rw [← down_prefix]
  have h : (fun v => c.down ∘ slottedInputs c a v) = slottedInputs c a := by
    funext v n
    exact (c.aligned_iff_down _).mp (c.next_aligned (a v n))
  rw [h]

 theorem continuous_cut_le_slotted (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    FifoPrefixAccounting.arrivals a marks level hl v n ≤
      FifoPrefixAccounting.arrivals (slottedInputs c a) marks level hl v n :=
  FifoPrefixAccounting.arrivals_mono a _ marks (fun v n => (c.lt_next (a v n)).le) level hl v n

private theorem max_le_max_add {a b x y h : ℝ} (ha : a ≤ x + h) (hb : b ≤ y + h) :
    max a b ≤ max x y + h := by
  apply max_le <;> linarith [le_max_left x y, le_max_right x y]

/-- A uniform perturbation of releases costs at most that perturbation,
not one perturbation per job. -/
theorem fifo_latency {early late : ℕ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ n, early n ≤ late n + h) (n : ℕ) :
    fifoDeparture early n ≤ fifoDeparture late n + h := by
  induction n with
  | zero =>
    simp only [fifoDeparture_zero]
    have hm := max_le_max_add (ha 0) (show (0 : ℝ) ≤ 0 + h by linarith)
    linarith
  | succ n ih =>
    simp only [fifoDeparture_succ]
    have hm := max_le_max_add (ha (n + 1)) ih
    linarith

 theorem map_merge (f : ℝ → ℝ) (hf : Monotone f) (a b : ℕ → ℝ) (n : ℕ) :
    mergeArrivals (f ∘ a) (f ∘ b) n = f (mergeArrivals a b n) := by
  induction n generalizing a b with
  | zero => exact hf.map_min.symm
  | succ n ih =>
    change max (mergeArrivals (f ∘ arrivalTail a) (f ∘ b) n)
      (mergeArrivals (f ∘ a) (f ∘ arrivalTail b) n) =
      f (max (mergeArrivals (arrivalTail a) b n) (mergeArrivals a (arrivalTail b) n))
    rw [ih, ih, hf.map_max]

 theorem incoming_latency {d : ℕ} (stage : Fin d) (early late : TailCoupling.Inputs d)
    (marks : TailCoupling.Marks d) {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ v n, early v n ≤ late v n + h) (v : Butterfly.Address d) (n : ℕ) :
    FifoLayerAccounting.incoming stage early marks v n ≤
      FifoLayerAccounting.incoming stage late marks v n + h := by
  have hd (v : Butterfly.Address d) (port : Bool) (n : ℕ) :
      FifoLayerAccounting.departures early marks v port n ≤
        FifoLayerAccounting.departures late marks v port n + h := by
    simp only [FifoLayerAccounting.departures, FifoInitialState.empty_eq]
    apply fifo_latency hh
    intro j
    exact ha v _
  unfold FifoLayerAccounting.incoming
  calc
    _ ≤ mergeArrivals (fun n => FifoLayerAccounting.departures late marks v false n + h)
        (fun n => FifoLayerAccounting.departures late marks (Butterfly.flipBit stage v) true n + h) n :=
      mergeArrivals_mono _ _ _ _ (hd v false) (hd _ true) n
    _ = _ := map_merge (fun x => x + h) (fun _ _ hab => add_le_add hab le_rfl) _ _ n

/-- The same latency allowance propagates through every level. In
particular, it does not accumulate a factor equal to network depth. -/
theorem prefix_latency {d : ℕ} (early late : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d) {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ v n, early v n ≤ late v n + h) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    FifoPrefixAccounting.arrivals early marks level hl v n ≤
      FifoPrefixAccounting.arrivals late marks level hl v n + h := by
  induction level generalizing v n with
  | zero => exact ha v n
  | succ level ih =>
    rw [FifoPrefixAccounting.arrivals_succ, FifoPrefixAccounting.arrivals_succ]
    exact incoming_latency _ _ _ _ hh (ih (by omega)) v n

/-- A physical slotted FIFO network driven by the same asynchronous
external arrivals completes each indexed output-cut event between its
continuous counterpart and one slot later. Marks are shared local ranks. -/
theorem slotted_cut_sandwich (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d) (level : ℕ) (hl : level ≤ d)
    (v : Butterfly.Address d) (n : ℕ) :
    FifoPrefixAccounting.arrivals a marks level hl v n ≤
      FifoPrefixAccounting.arrivals (slottedInputs c a) marks level hl v n ∧
    FifoPrefixAccounting.arrivals (slottedInputs c a) marks level hl v n ≤
      FifoPrefixAccounting.arrivals a marks level hl v n + c.width := by
  constructor
  · exact continuous_cut_le_slotted c a marks level hl v n
  · exact prefix_latency _ _ marks c.width_pos.le
      (fun v n => c.next_le_add_width (a v n)) level hl v n

/-- Arrivals moved before an observation time all come from the following
single slot. This holds without independence or any Poisson assumption. -/
theorem rounded_count_le_window (c : Clock) (a : ℕ → ℝ) (t : ℝ) :
    FiniteCountingWindows.natMeasure (c.down ∘ a) (Set.Iic t) ≤
      FiniteCountingWindows.natMeasure a (Set.Iic t) +
      FiniteCountingWindows.natMeasure a (Set.Ioc t (t + c.width)) := by
  classical
  unfold FiniteCountingWindows.natMeasure
  rw [MeasureTheory.Measure.sum_apply _ measurableSet_Iic,
    MeasureTheory.Measure.sum_apply _ measurableSet_Iic,
    MeasureTheory.Measure.sum_apply _ measurableSet_Ioc, ← tsum_add]
  apply tsum_le_tsum
  intro n
  simp only [MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
    MeasureTheory.Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply,
    Pi.one_apply, Set.mem_Iic, Set.mem_Ioc, Function.comp_apply]
  by_cases hRound : c.down (a n) ≤ t
  · have hNext : a n ≤ t + c.width := by
      have h := c.lt_down_add_width (a n)
      linarith
    by_cases hOld : a n ≤ t
    · simp [hRound, hOld]
    · have hWindow : t < a n ∧ a n ≤ t + c.width := ⟨lt_of_not_ge hOld, hNext⟩
      simp [hRound, hOld, hWindow]
  · simp only [hRound, ite_false]
    exact zero_le

/-- The complete pathwise upper population comparison, with the actual
external one-slot count rather than an assumed error bound. -/
theorem advanced_prefix_population_window (c : Clock) {d : ℕ} (a : TailCoupling.Inputs d)
    (marks : Fin d → TailCoupling.Marks d)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (t : ℝ) (level : ℕ) (hl : level ≤ d)
    (hFinite : FifoLayerAccounting.inputCount (fun v => c.down ∘ a v) t ≠ ⊤) :
    FifoPrefixAccounting.prefixPopulation (fun v => c.down ∘ a v) marks t level hl ≤
      FifoPrefixAccounting.prefixPopulation a marks t level hl +
        ∑ v : Butterfly.Address d, FiniteCountingWindows.natMeasure (a v) (Set.Ioc t (t + c.width)) := by
  apply advanced_prefix_population c a marks hInfinite t level hl _ hFinite
  unfold FifoLayerAccounting.inputCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun v _ => rounded_count_le_window c (a v) t)

@[simp] theorem Clock.next_zero (c : Clock) : c.next 0 = c.width := by simp [next]
 theorem Clock.next_le_phase_iff (c : Clock) {phase : ℝ} (hp : 0 ≤ phase)
    (hp' : phase < c.width) (t : ℝ) : c.next t ≤ phase ↔ t < 0 := by
  constructor
  · intro h
    by_contra hn
    have hm := c.next_mono (le_of_not_gt hn)
    rw [c.next_zero] at hm
    linarith
  · intro ht
    have hf : ⌊(c.slots : ℝ) * t⌋ < 0 := Int.floor_lt.mpr (by
      simpa using mul_neg_of_pos_of_neg c.slots_pos ht)
    have hc : (⌊(c.slots : ℝ) * t⌋ : ℝ) + 1 ≤ 0 := by
      exact_mod_cast (show ⌊(c.slots : ℝ) * t⌋ + 1 ≤ 0 by omega)
    have hn : c.next t ≤ 0 := by
      unfold next down width
      rw [← add_div]
      exact div_nonpos_of_nonpos_of_nonneg hc c.slots_pos.le
    exact hn.trans hp

 theorem Clock.next_add_one (c : Clock) (t : ℝ) : c.next (t + 1) = c.next t + 1 := by
  unfold next
  rw [c.down_add_one]
  ring

/-- The rounding construction also preserves the actual bilateral FIFO
recurrence, so it applies to stationary queues, not only empty-start queues. -/
theorem bilateral_fifo_rounding (c : Clock) (a departure : ℤ → ℝ)
    (hRec : ∀ i, departure (i + 1) = max (a (i + 1)) (departure i) + 1) (i : ℤ) :
    c.next (departure (i + 1)) = max (c.next (a (i + 1))) (c.next (departure i)) + 1 := by
  rw [hRec, c.next_add_one, c.next_mono.map_max]

end ButterflyQueues.SlottedTime












