module
public import ButterflyQueues.PSVirtualPattern
public import ButterflyQueues.PSClockJacobian
public import ButterflyQueues.ExponentialOrigin
public import ButterflyQueues.PSPoissonBusyInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSVirtualFrameCoordinates
open PSVirtualPattern

def vector (n : ℕ) (data : Frame n) : Fin (n + 1) → ℝ := fun i => clock n data (i.val + 1)

theorem vector_castSucc (n : ℕ) (data : Frame n) (i : Fin n) :
    vector n data i.castSucc = data.2 i := by
  change clock n data (i.val + 1) = _
  rw [clock_middle n data (i.val + 1) (by omega) (by have := i.isLt; omega)]
  congr 1

theorem vector_last (n : ℕ) (data : Frame n) : vector n data (Fin.last n) = data.1 :=
  clock_tail n data _ (by simp)

theorem virtualGood_chain (m : ℕ) (c : ℕ → ℝ) (h0 : c 0 = 0) :
    PSVirtualClock.VirtualGood (fun i : Fin m => c (i.val + 1)) ↔
      ∀ i : Fin m, c i.val < c (i.val + 1) ∧ c (i.val + 1) - c i.val < 1 := by
  induction m with
  | zero => simp [PSVirtualClock.VirtualGood]
  | succ m ih =>
      have hl : PSVirtualClock.lastOrZero (fun i : Fin m => c (i.val + 1)) = c m := by
        cases m with
        | zero => exact h0.symm
        | succ m => rfl
      change (PSVirtualClock.VirtualGood (fun i : Fin m => c (i.val + 1)) ∧
        PSVirtualClock.lastOrZero (fun i : Fin m => c (i.val + 1)) < c (m + 1) ∧
        c (m + 1) < PSVirtualClock.lastOrZero (fun i : Fin m => c (i.val + 1)) + 1) ↔ _
      rw [ih, hl]
      constructor
      · rintro ⟨hp, h1, h2⟩ i
        exact Fin.lastCases (by simpa using And.intro h1 (by linarith : c (m + 1) - c m < 1))
          (fun j => hp j) i
      · intro h
        exact ⟨fun j => h j.castSucc, (h (Fin.last m)).1, by
          have ht := (h (Fin.last m)).2
          change c (m + 1) - c m < 1 at ht
          linarith⟩

theorem vector_good (n : ℕ) (data : Frame n) :
    PSVirtualClock.VirtualGood (vector n data) ↔ data ∈ admissible n :=
  virtualGood_chain (n + 1) (clock n data) (clock_zero n data)

theorem sum_prefix {m : ℕ} (i : Fin m) (f : ℕ → ℕ) :
    (∑ j : Fin m with j < i, f j.val) = ∑ j ∈ Finset.range i.val, f j := by
  classical
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j hj k hk he
    exact Fin.ext he
  · intro j hj
    have hji := Finset.mem_range.mp hj
    exact ⟨⟨j, hji.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
  · intro j hj
    rfl

theorem alive_eq_backward (n : ℕ) (data : Frame n) (i : Fin (n + 1)) :
    PSClockCells.aliveBefore (vector n data) i = PSVirtualCounts.backward (clock n data) (i.val + 1) := by
  classical
  have hb : PSVirtualCounts.backward (clock n data) (i.val + 1) =
      (∑ j ∈ Finset.range i.val, if clock n data (i.val + 1) - clock n data (j + 1) < 1 then 1 else 0) +
        (if clock n data (i.val + 1) < 1 then 1 else 0) := by
    unfold PSVirtualCounts.backward
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_range_succ']
    simp only [clock_zero, sub_zero]
  rw [hb]
  change ((if clock n data (i.val + 1) < 1 then 1 else 0) +
    ∑ j : Fin (n + 1) with j < i, if clock n data (i.val + 1) - clock n data (j.val + 1) < 1 then 1 else 0) = _
  rw [sum_prefix i (fun j => if clock n data (i.val + 1) - clock n data (j + 1) < 1 then 1 else 0)]
  exact add_comm _ _

theorem backward_positive (n : ℕ) {data : Frame n} (hg : data ∈ admissible n) (i : Fin (n + 1)) :
    1 ≤ PSVirtualCounts.backward (clock n data) (i.val + 1) := by
  rw [PSVirtualCounts.le_backward_iff _ (clock_monotone n hg)]
  exact ⟨by omega, by simpa using (hg i).2⟩

theorem populationWeight_vector (n : ℕ) {data : Frame n} (hg : data ∈ admissible n) :
    populationWeight n data = ∏ i : Fin (n + 1), PSClockCells.aliveBefore (vector n data) i := by
  classical
  unfold populationWeight
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.prod_range_succ']
  have hz : PSVirtualCounts.backward (clock n data) 0 = 0 := by simp [PSVirtualCounts.backward]
  rw [hz, max_eq_left (by omega : 0 ≤ 1), mul_one]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← alive_eq_backward n data i, max_eq_right]
  rw [alive_eq_backward]
  exact backward_positive n hg i

theorem vector_preserving (n : ℕ) :
    MeasurePreserving (vector n) ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he (data : Frame n) : e (vector n data) = data := by
    change (vector n data (Fin.last n), fun i => vector n data ((Fin.last n).succAbove i)) = data
    rw [Fin.succAbove_last]
    exact Prod.ext (vector_last n data) (funext (vector_castSucc n data))
  have hf : vector n = e.symm := by
    funext data
    apply e.injective
    rw [e.apply_symm_apply]
    exact he data
  rw [hf]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm

def vectorDensity (n : ℕ) : (Fin (n + 1) → ℝ) → ENNReal :=
  {x | PSVirtualClock.VirtualGood x}.indicator
    (fun x => ENNReal.ofReal (∏ i, (PSClockCells.aliveBefore x i : ℝ)))

theorem measurable_vectorDensity (n : ℕ) : Measurable (vectorDensity n) := by
  have hm (i : Fin (n + 1)) : Measurable (fun x : Fin (n + 1) → ℝ => PSClockCells.aliveBefore x i) := by
    unfold PSClockCells.aliveBefore
    exact (Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const).add (Finset.measurable_sum _ (fun j _ =>
        Measurable.ite (measurableSet_lt ((measurable_pi_apply i).sub (measurable_pi_apply j)) measurable_const)
          measurable_const measurable_const))
  apply Measurable.indicator _ (PSClockCells.isOpen_virtualGood (n + 1)).measurableSet
  apply Measurable.ennreal_ofReal
  exact Finset.measurable_prod _ (fun i _ => (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hm i))

theorem density_vector (n : ℕ) : density n = vectorDensity n ∘ vector n := by
  classical
  funext data
  by_cases hg : data ∈ admissible n
  · have hv : vector n data ∈ {x | PSVirtualClock.VirtualGood x} := (vector_good n data).mpr hg
    simp only [density, vectorDensity, Function.comp_apply, Set.indicator_of_mem hg, Set.indicator_of_mem hv]
    rw [populationWeight_vector n hg, ← Nat.cast_prod, ENNReal.ofReal_natCast]
  · have hv : vector n data ∉ {x | PSVirtualClock.VirtualGood x} := by
      intro hh
      exact hg ((vector_good n data).mp hh)
    simp only [density, vectorDensity, Function.comp_apply, Set.indicator_of_notMem hg, Set.indicator_of_notMem hv]

/-- The reversal-law frame and the source-law virtual vector carry exactly
the same weighted measure, with no density-identification hypothesis. -/
theorem weighted_vector_law (n : ℕ) :
    (weightedLaw n).map (vector n) =
      ((volume : Measure (Fin (n + 1) → ℝ)).restrict {x | PSVirtualClock.VirtualGood x}).withDensity
        (fun x => ENNReal.ofReal (∏ i, (PSClockCells.aliveBefore x i : ℝ))) := by
  rw [weightedLaw, density_vector]
  rw [ExponentialOrigin.map_withDensity_comp _ _ (vector_preserving n).measurable _
    (measurable_vectorDensity n), (vector_preserving n).map_eq]
  exact withDensity_indicator (PSClockCells.isOpen_virtualGood (n + 1)).measurableSet _

theorem reference_vector_law (n : ℕ) (rate : NNReal) :
    (referenceLaw n rate).map (vector n) = PSPoissonBusyInput.virtualInputLaw (n + 1) rate := by
  rw [referenceLaw, Measure.map_smul _ (vector_preserving n).measurable.aemeasurable,
    weighted_vector_law, PSPoissonBusyInput.virtualInputLaw]
  congr 1
  congr 1
  push_cast
  ring

/-- The reversal-invariant finite-pattern reference measure has the actual
stopped Poisson input law, after the concrete physical PS clock map. -/
theorem reference_source_identification (n : ℕ) (rate : NNReal) (hr : 0 < rate) :
    MeasurePreserving (PSVirtualClock.physical ∘ vector n) (referenceLaw n rate)
      (((Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate)).restrict
        (PSPoissonBusyInput.busyEvent (n + 1))).map
        (fun gaps => PSArrivalCoordinates.cumulative (n + 1) (fun i => gaps i.val))) := by
  have hv : MeasurePreserving (vector n) (referenceLaw n rate)
      (PSPoissonBusyInput.virtualInputLaw (n + 1) rate) :=
    ⟨(vector_preserving n).measurable, reference_vector_law n rate⟩
  exact (PSPoissonBusyInput.virtual_input_identification (n + 1) rate (by exact_mod_cast hr)).comp hv
end ButterflyQueues.PSVirtualFrameCoordinates