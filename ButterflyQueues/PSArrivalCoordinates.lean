module
public import ButterflyQueues.PSClockJacobian
public import ButterflyQueues.PSPoissonPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace ButterflyQueues.PSArrivalCoordinates
abbrev Space (m : ℕ) := Fin m → ℝ

def cumulative (m : ℕ) : Space m →L[ℝ] Space m :=
  ContinuousLinearMap.pi (fun i => ∑ j : Fin m with j ≤ i,
    (ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ))

theorem cumulative_apply {m : ℕ} (x : Space m) (i : Fin m) :
    cumulative m x i = ∑ j : Fin m with j ≤ i, x j := by
  simp [cumulative, ContinuousLinearMap.sum_apply]

theorem cumulative_matrix {m : ℕ} (i j : Fin m) :
    LinearMap.toMatrix' (cumulative m).toLinearMap i j = if j ≤ i then 1 else 0 := by
  classical
  rw [LinearMap.toMatrix'_apply]
  change cumulative m (Pi.single j 1) i = _
  rw [cumulative_apply]
  simp [Pi.single_apply, eq_comm]

theorem cumulative_det (m : ℕ) : (cumulative m).toLinearMap.det = 1 := by
  classical
  have ht : (LinearMap.toMatrix' (cumulative m).toLinearMap).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [cumulative_matrix, ite_eq_right (not_le.mpr hij)]
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular _ ht]
  have hd (i : Fin m) : LinearMap.toMatrix' (cumulative m).toLinearMap i i = 1 := by
    rw [cumulative_matrix, ite_eq_left le_rfl]
  simp only [hd, Finset.prod_const_one]

theorem cumulative_injective (m : ℕ) : Function.Injective (cumulative m) := by
  apply LinearMap.ker_eq_bot.mp
  by_contra h
  have he := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
  rw [cumulative_det] at he
  exact one_ne_zero he

theorem cumulative_surjective (m : ℕ) : Function.Surjective (cumulative m) :=
  LinearMap.surjective_of_injective (cumulative_injective m)

/-- Cumulative arrival epochs are a unit-Jacobian change of coordinates
from independent interarrival gaps. -/
theorem cumulative_preserving (m : ℕ) :
    MeasurePreserving (cumulative m) (volume : Measure (Space m)) volume := by
  refine ⟨(cumulative m).measurable, ?_⟩
  have he := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure (Space m)) (s := Set.univ)
    (f' := fun _ => cumulative m) MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (cumulative m).hasFDerivAt.hasFDerivWithinAt)
    (cumulative_injective m).injOn
  have hOne : (volume : Measure (Space m)).withDensity (fun _ => (1 : ENNReal)) = volume := by
    change (volume : Measure (Space m)).withDensity (1 : Space m → ENNReal) = volume
    exact withDensity_one
  simpa only [cumulative_det, abs_one, ENNReal.ofReal_one, Measure.restrict_univ,
    hOne, Set.image_univ, (cumulative_surjective m).range_eq] using he

theorem cumulative_castSucc {m : ℕ} (x : Space (m + 1)) (i : Fin m) :
    cumulative (m + 1) x i.castSucc = cumulative m (fun j => x j.castSucc) i := by
  classical
  simp only [cumulative_apply, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  have hn : ¬(Fin.last m ≤ i.castSucc) := by
    change ¬m ≤ i.val
    exact not_le.mpr i.isLt
  simp only [hn, ↓reduceIte, add_zero, Fin.castSucc_le_castSucc_iff]

theorem cumulative_last {m : ℕ} (x : Space (m + 1)) :
    cumulative (m + 1) x (Fin.last m) = ∑ j, x j := by
  classical
  rw [cumulative_apply]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hnot
  exact False.elim (hnot (Finset.mem_filter.mpr ⟨hi, Fin.le_last i⟩))

theorem lastOrZero_cumulative {m : ℕ} (x : Space m) :
    PSVirtualClock.lastOrZero (cumulative m x) = ∑ j, x j := by
  cases m with
  | zero => simp [PSVirtualClock.lastOrZero]
  | succ m => exact cumulative_last x

def GapGood : {m : ℕ} → Space m → Prop
  | 0, _ => True
  | m + 1, x => GapGood (fun i : Fin m => x i.castSucc) ∧
      0 < x (Fin.last m) ∧ ∑ i, x i < (m + 1 : ℝ)

theorem physicalGood_cumulative {m : ℕ} (x : Space m) :
    PSVirtualClock.PhysicalGood (cumulative m x) ↔ GapGood x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hp : (fun i : Fin m => cumulative (m + 1) x i.castSucc) =
          cumulative m (fun i => x i.castSucc) := funext (cumulative_castSucc x)
      simp only [PSVirtualClock.PhysicalGood, hp, ih, lastOrZero_cumulative,
        cumulative_last, GapGood]
      rw [Fin.sum_univ_castSucc]
      constructor
      · rintro ⟨h, hpos, hbound⟩
        exact ⟨h, by linarith, hbound⟩
      · rintro ⟨h, hpos, hbound⟩
        exact ⟨h, by linarith, hbound⟩

theorem gapGood_positive {m : ℕ} {x : Space m} (hx : GapGood x) : ∀ i, 0 < x i := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
      intro i
      exact Fin.lastCases hx.2.1 (fun j => ih hx.1 j) i

theorem gapGood_sum_bound {m : ℕ} {x : Space m} (hx : GapGood x) :
    ∑ i, x i ≤ (m + 1 : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
      have h := hx.2.2
      exact h.le.trans (by push_cast; linarith)

theorem measurableSet_physicalGood (m : ℕ) :
    MeasurableSet {a : Space m | PSVirtualClock.PhysicalGood a} := by
  rw [← PSVirtualClock.physical_image m]
  exact (PSClockCells.isOpen_virtualGood m).measurableSet.image_of_continuousOn_injOn
    (PSVirtualClock.continuous_physical m).continuousOn
    (fun x hx y hy he => PSVirtualClock.physical_injective hx hy he)

theorem measurableSet_gapGood (m : ℕ) : MeasurableSet {x : Space m | GapGood x} := by
  have he : {x : Space m | GapGood x} =
      (cumulative m) ⁻¹' {a | PSVirtualClock.PhysicalGood a} := by
    ext x
    exact (physicalGood_cumulative x).symm
  rw [he]
  exact (cumulative m).measurable (measurableSet_physicalGood m)

theorem cumulative_busy_preserving (m : ℕ) :
    MeasurePreserving (cumulative m)
      ((volume : Measure (Space m)).restrict {x | GapGood x})
      (volume.restrict {a | PSVirtualClock.PhysicalGood a}) := by
  have he : (cumulative m) ⁻¹' {a | PSVirtualClock.PhysicalGood a} =
      {x : Space m | GapGood x} := by
    ext x
    exact physicalGood_cumulative x
  have hp := (cumulative_preserving m).restrict_preimage (measurableSet_physicalGood m)
  rw [he] at hp
  exact hp

/-- An independent exponential prefix followed by no arrival until the
busy-period completion has the concrete constant arrival-epoch density. -/
theorem completed_epoch_law (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    (((((Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)).restrict {x | GapGood x}).prod
      (ProbabilityTheory.expMeasure rate)).restrict
        (ExponentialRestart.survive (fun x : Space m => max 0 ((m + 1 : ℝ) - ∑ i, x i)))).map
        (fun z => cumulative m z.1)) =
      ((volume : Measure (Space m)).restrict {a | PSVirtualClock.PhysicalGood a}).withDensity
        (fun _ => ENNReal.ofReal (rate ^ m * Real.exp (-rate * (m + 1)))) := by
  have hLaw := PSPoissonPrefix.completed_prefix_law m rate hr (m + 1)
    {x | GapGood x} (measurableSet_gapGood m)
    (fun x hx i => (gapGood_positive hx i).le) (fun x hx => gapGood_sum_bound hx)
  have he := congrArg (fun μ : Measure (Space m) => μ.map (cumulative m)) hLaw
  rw [Measure.map_map (cumulative m).measurable measurable_fst] at he
  have hw : Measurable (fun _ : Space m =>
      ENNReal.ofReal (rate ^ m * Real.exp (-rate * (m + 1)))) := measurable_const
  have hMap := ExponentialOrigin.map_withDensity_comp
    ((volume : Measure (Space m)).restrict {x | GapGood x})
    (cumulative m) (cumulative m).measurable _ hw
  rw [(cumulative_busy_preserving m).map_eq] at hMap
  exact he.trans hMap
end ButterflyQueues.PSArrivalCoordinates