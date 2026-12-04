module
public import ButterflyQueues.TailCoupling
public import ButterflyQueues.MergeRate
public import ButterflyQueues.Butterfly

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.TailCoupling

theorem equivalent_trans {T : Type*} {a b c : ℕ → T}
    (hab : Equivalent a b) (hbc : Equivalent b c) : Equivalent a c := by
  obtain ⟨i, j, hij⟩ := hab
  obtain ⟨k, l, hkl⟩ := hbc
  refine ⟨i + k, j + l, ?_⟩
  funext n
  have h1 := congrFun hij (n + k)
  have h2 := congrFun hkl (n + j)
  dsimp only [drop] at *
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1.trans (by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2)

def prepend (past : List ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : n < past.length then past[n] else a (n - past.length)

theorem prepend_drop (past : List ℝ) (a : ℕ → ℝ) :
    drop (prepend past a) past.length = a := by
  funext n
  simp [drop, prepend]

theorem prepend_equivalent (past : List ℝ) (a : ℕ → ℝ) :
    Equivalent (prepend past a) a := by
  refine ⟨past.length, 0, ?_⟩
  rw [prepend_drop]
  funext n
  rfl

/-- A finite initial queue contributes a finite departure past and a finite
clearance time. Every physical finite unit-work FIFO state has this form. -/
structure InitialQueue where
  past : List ℝ
  clearance : ℝ
  ordered : Monotone (fun i : Fin past.length => past[i])
  before : ∀ i : Fin past.length, past[i] ≤ clearance

def InitialQueue.empty : InitialQueue where
  past := []
  clearance := 0
  ordered := by intro i; exact Fin.elim0 i
  before := by intro i; exact Fin.elim0 i

/-- One job in service with the given residual work, followed by `waiting`
unit-work jobs. For physical unit-work states the residual lies in [0, 1]. -/
def InitialQueue.busy (waiting : ℕ) (residual : ℝ) : InitialQueue where
  past := List.ofFn (fun i : Fin (waiting + 1) => residual + (i.val : ℝ))
  clearance := residual + (waiting : ℝ)
  ordered := by
    intro i j hij
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    have h : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
    linarith
  before := by
    intro i
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    have hi := i.isLt
    simp only [List.length_ofFn] at hi
    have h : (i.val : ℝ) ≤ (waiting : ℝ) := Nat.cast_le.mpr (by omega)
    linarith

noncomputable def output (initial : InitialQueue) (a : ℕ → ℝ) : ℕ → ℝ :=
  prepend initial.past (FifoInitialState.departure a initial.clearance)

theorem departure_monotone (a : ℕ → ℝ) (c : ℝ) :
    Monotone (FifoInitialState.departure a c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [FifoInitialState.departure_succ]
  linarith [le_max_right (a (n + 1)) (FifoInitialState.departure a c n)]

theorem clearance_le_departure (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    c ≤ FifoInitialState.departure a c n := by
  have hZero : c ≤ FifoInitialState.departure a c 0 := by
    rw [FifoInitialState.departure_zero]
    linarith [le_max_right (a 0) c]
  exact hZero.trans (departure_monotone a c (Nat.zero_le n))

theorem output_monotone (initial : InitialQueue) (a : ℕ → ℝ) :
    Monotone (output initial a) := by
  intro i j hij
  dsimp only [output, prepend]
  split_ifs with hi hj hj
  · exact initial.ordered (show (⟨i, hi⟩ : Fin initial.past.length) ≤ ⟨j, hj⟩ from hij)
  · exact (initial.before ⟨i, hi⟩).trans (clearance_le_departure a _ _)
  · omega
  · exact departure_monotone a _ (Nat.sub_le_sub_right hij _)

theorem output_average (initial : InitialQueue) (a : ℕ → ℝ) (mean : ℝ)
    (hLoad : 1 < mean) (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n => output initial a n / (n : ℝ)) atTop (𝓝 mean) := by
  have h := BilateralRates.average_sub _ mean
    (FifoInitialState.departure_average a initial.clearance mean hLoad hMean) initial.past.length
  apply h.congr'
  filter_upwards [eventually_ge_atTop initial.past.length] with n hn
  simp only [output, prepend, dite_eq_right (not_lt.mpr hn)]

theorem switch_output_equivalent (a b : ℕ → ℝ) (marks : ℤ → Bool)
    (h : Equivalent a b) (port : Bool) (first second : InitialQueue) (mean q : ℝ)
    (hq : 0 < q) (hLoad : q < mean)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean))
    (hDensity : Tendsto (fun n => (Nat.count (fun k : ℕ => marks (k : ℤ) = port) n : ℝ) /
      (n : ℝ)) atTop (𝓝 q)) :
    Equivalent
      (output first (fun n => a (Nat.nth (fun k : ℕ => marks (k : ℤ) = port) n)))
      (output second (fun n => b (Nat.nth (fun k => coupledMarks a b marks k = port) n))) := by
  apply equivalent_trans (prepend_equivalent _ _)
  apply equivalent_trans (switch_equivalent a b (fun n => marks (n : ℤ)) (coupledMarks a b marks)
    (alignment a b).1 (alignment a b).2 (alignment_spec a b h) (coupledMarks_align a b marks)
    port first.clearance second.clearance mean q hq hLoad hMean hDensity)
  exact equivalent_symm (prepend_equivalent _ _)

theorem switch_output_average (a : ℕ → ℝ) (marks : ℕ → Bool) (port : Bool)
    (initial : InitialQueue) (mean q : ℝ) (hq : 0 < q) (hLoad : q < mean)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean))
    (hDensity : Tendsto (fun n => (Nat.count (fun k => marks k = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 q)) :
    Tendsto (fun n => output initial
      (fun j => a (Nat.nth (fun k => marks k = port) j)) n / (n : ℝ))
      atTop (𝓝 (mean * q⁻¹)) := by
  apply output_average
  · have hDiv := (lt_div_iff₀ hq).mpr (show 1 * q < mean by simpa using hLoad)
    simpa only [div_eq_mul_inv] using hDiv
  · exact selectedArrival_average a _ mean q hq hMean hDensity

theorem unbounded_of_average (a : ℕ → ℝ) (mean : ℝ) (hMean : 0 < mean)
    (h : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    ∀ t : ℝ, ∃ n, t ≤ a n := by
  have hProduct := h.pos_mul_atTop hMean
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hTimes : Tendsto a atTop atTop := by
    apply hProduct.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  intro t
  exact ((tendsto_atTop.mp hTimes) t).exists

abbrev Inputs (d : ℕ) := Butterfly.Address d → ℕ → ℝ
abbrev InitialLayer (d : ℕ) := Butterfly.Address d → Bool → InitialQueue
abbrev Marks (d : ℕ) := Butterfly.Address d → ℤ → Bool

noncomputable def leftOutput {d : ℕ} (x : Inputs d × Inputs d)
    (initial : InitialLayer d) (marks : Marks d) (v : Butterfly.Address d) (port : Bool) : ℕ → ℝ :=
  output (initial v port) (fun n => x.1 v (Nat.nth (fun k : ℕ => marks v (k : ℤ) = port) n))

noncomputable def rightOutput {d : ℕ} (x : Inputs d × Inputs d)
    (initial : InitialLayer d) (marks : Marks d) (v : Butterfly.Address d) (port : Bool) : ℕ → ℝ :=
  output (initial v port) (fun n => x.2 v
    (Nat.nth (fun k => coupledMarks (x.1 v) (x.2 v) (marks v) k = port) n))

noncomputable def step {d : ℕ} (stage : Fin d) (first second : InitialLayer d)
    (marks : Marks d) (x : Inputs d × Inputs d) : Inputs d × Inputs d :=
  (fun v => mergeArrivals (leftOutput x first marks v false)
      (leftOutput x first marks (Butterfly.flipBit stage v) true),
   fun v => mergeArrivals (rightOutput x second marks v false)
      (rightOutput x second marks (Butterfly.flipBit stage v) true))

def Good {d : ℕ} (x : Inputs d × Inputs d) (mean : ℝ) : Prop :=
  ∀ v, Equivalent (x.1 v) (x.2 v) ∧
    Tendsto (fun n => x.1 v n / (n : ℝ)) atTop (𝓝 mean)

def Densities {d : ℕ} (marks : Marks d) (p : ℝ) : Prop :=
  ∀ v port, Tendsto (fun n => (Nat.count (fun k : ℕ => marks v (k : ℤ) = port) n : ℝ) /
    (n : ℝ)) atTop (𝓝 (if port then p else 1 - p))

theorem step_good {d : ℕ} (stage : Fin d) (first second : InitialLayer d)
    (marks : Marks d) (x : Inputs d × Inputs d) (mean p : ℝ)
    (hp : 0 < p) (hpOne : p < 1) (hLoad : max p (1 - p) < mean)
    (hGood : Good x mean) (hDensity : Densities marks p) :
    Good (step stage first second marks x) mean := by
  have hq : 0 < 1 - p := sub_pos.mpr hpOne
  have hMean : 0 < mean := hp.trans ((le_max_left _ _).trans_lt hLoad)
  have hPos (port : Bool) : 0 < (if port then p else 1 - p) := by cases port <;> assumption
  have hPortLoad (port : Bool) : (if port then p else 1 - p) < mean := by
    cases port
    · exact (le_max_right _ _).trans_lt hLoad
    · exact (le_max_left _ _).trans_lt hLoad
  have hEq (v) (port : Bool) : Equivalent (leftOutput x first marks v port)
      (rightOutput x second marks v port) :=
    switch_output_equivalent (x.1 v) (x.2 v) (marks v) (hGood v).1 port
      (first v port) (second v port) mean _ (hPos port) (hPortLoad port)
      (hGood v).2 (hDensity v port)
  have hRate (v) (port : Bool) : Tendsto
      (fun n => leftOutput x first marks v port n / (n : ℝ))
      atTop (𝓝 (mean * (if port then p else 1 - p)⁻¹)) :=
    switch_output_average (x.1 v) (fun n => marks v (n : ℤ)) port (first v port)
      mean _ (hPos port) (hPortLoad port) (hGood v).2 (hDensity v port)
  have hMonoL (v) (port) : Monotone (leftOutput x first marks v port) := output_monotone _ _
  have hMonoR (v) (port) : Monotone (rightOutput x second marks v port) := output_monotone _ _
  intro v
  constructor
  · exact merge_equivalent _ _ _ _ (hMonoL v false) (hMonoL _ true)
      (hMonoR v false) (hMonoR _ true) (hEq v false) (hEq _ true)
      (unbounded_of_average _ _ (mul_pos hMean (inv_pos.mpr hq)) (hRate v false))
      (unbounded_of_average _ _ (mul_pos hMean (inv_pos.mpr hp)) (hRate _ true))
  · have hMerged := mergeArrivals_average
      (leftOutput x first marks v false)
      (leftOutput x first marks (Butterfly.flipBit stage v) true)
      (mean * (1 - p)⁻¹) (mean * p⁻¹)
      (hMonoL v false) (hMonoL (Butterfly.flipBit stage v) true)
      (mul_pos hMean (inv_pos.mpr hq)) (mul_pos hMean (inv_pos.mpr hp))
      (hRate v false) (hRate (Butterfly.flipBit stage v) true)
    have hIdentity : (mean * (1 - p)⁻¹) * (mean * p⁻¹) /
        (mean * (1 - p)⁻¹ + mean * p⁻¹) = mean := by field_simp; ring
    rw [hIdentity] at hMerged
    exact hMerged

noncomputable def network (d : ℕ) (first second : Fin d → InitialLayer d)
    (marks : Fin d → Marks d) (external : Inputs d × Inputs d) :
    (level : ℕ) → level ≤ d → Inputs d × Inputs d
  | 0, _ => external
  | level + 1, h => step ⟨level, Nat.lt_of_succ_le h⟩
      (first ⟨level, Nat.lt_of_succ_le h⟩) (second ⟨level, Nat.lt_of_succ_le h⟩)
      (marks ⟨level, Nat.lt_of_succ_le h⟩)
      (network d first second marks external level (Nat.le_of_succ_le h))

/-- Induction through the actual butterfly wiring: every downstream arrival
stream has a common tail under the constructed local routing coupling. Initial
packets are retained as finite output prefixes, rather than discarded. -/
theorem network_good (d : ℕ) (first second : Fin d → InitialLayer d)
    (marks : Fin d → Marks d) (external : Inputs d × Inputs d) (mean p : ℝ)
    (hp : 0 < p) (hpOne : p < 1) (hLoad : max p (1 - p) < mean)
    (hGood : Good external mean) (hDensity : ∀ stage, Densities (marks stage) p)
    (level : ℕ) (hLevel : level ≤ d) :
    Good (network d first second marks external level hLevel) mean := by
  induction level with
  | zero => exact hGood
  | succ level ih =>
      exact step_good _ _ _ _ _ mean p hp hpOne hLoad
        (ih (Nat.le_of_succ_le hLevel)) (hDensity _)

end ButterflyQueues.TailCoupling
