module
public import ButterflyQueues.PSClockCells
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace ButterflyQueues.PSClockCells

def activeCount {m : ℕ} (p : Code m) (i : Fin m) : ℕ :=
  (if p i none then 1 else 0) + ∑ j : Fin m with j < i, if p i (some j) then 1 else 0

theorem derivative_apply {m : ℕ} (p : Code m) (x : Space m) (i : Fin m) :
    derivative p x i = (if p i none then x i else 0) +
      ∑ j : Fin m with j < i, if p i (some j) then x i - x j else 0 := by
  classical
  simp only [derivative, row, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply]
  congr 1
  · cases h : p i none <;> simp [h, coordinate]
  · apply Finset.sum_congr rfl
    intro j hj
    cases h : p i (some j) <;> simp [h, coordinate]

theorem derivative_matrix_lower {m : ℕ} (p : Code m) :
    (LinearMap.toMatrix' (derivative p).toLinearMap).IsLowerTriangular := by
  classical
  intro i j hij
  rw [LinearMap.toMatrix'_apply]
  change derivative p (Pi.single j 1) i = 0
  rw [derivative_apply]
  have hne : i ≠ j := ne_of_lt hij
  have hroot : (Pi.single j (1 : ℝ) : Space m) i = 0 := by simp [Pi.single_apply, hne]
  rw [hroot]
  simp only [ite_self, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  have hki := (Finset.mem_filter.mp hk).2
  have hkj : k ≠ j := ne_of_lt (hki.trans hij)
  simp [Pi.single_apply, hkj]

theorem derivative_matrix_diag {m : ℕ} (p : Code m) (i : Fin m) :
    LinearMap.toMatrix' (derivative p).toLinearMap i i = (activeCount p i : ℝ) := by
  classical
  rw [LinearMap.toMatrix'_apply]
  change derivative p (Pi.single i 1) i = _
  rw [derivative_apply]
  simp only [Pi.single_eq_same, activeCount, Nat.cast_add, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
  simp [Pi.single_apply, hji]

theorem derivative_det {m : ℕ} (p : Code m) :
    (derivative p).toLinearMap.det = ∏ i, (activeCount p i : ℝ) := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular _ (derivative_matrix_lower p)]
  exact Finset.prod_congr rfl (fun i _ => derivative_matrix_diag p i)

/-- The physical arrival map's Jacobian is the number of active jobs
at each successive arrival, multiplied over the busy-period arrivals. -/
theorem derivative_abs_det {m : ℕ} (p : Code m) :
    |(derivative p).toLinearMap.det| = ∏ i, (activeCount p i : ℝ) := by
  rw [derivative_det, abs_of_nonneg]
  exact Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)

/-- Exact change of variables on a measurable busy-period cell.
The map and injectivity come from the concrete physical PS clock. -/
theorem physical_cell_map {m : ℕ} (p : Code m) {s : Set (Space m)}
    (hs : MeasurableSet s) (hCell : s ⊆ cell p)
    (hGood : ∀ x ∈ s, PSVirtualClock.VirtualGood x) :
    Measure.map PSVirtualClock.physical
      (((volume : Measure (Space m)).restrict s).withDensity
        (fun _ => ENNReal.ofReal (∏ i, (activeCount p i : ℝ)))) =
      volume.restrict (PSVirtualClock.physical '' s) := by
  have he := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure (Space m)) (f' := fun _ => derivative p) hs.nullMeasurableSet
    (fun x hx => physical_hasFDerivWithinAt hCell hx)
    (fun x hx y hy he => PSVirtualClock.physical_injective (hGood x hx) (hGood y hy) he)
  simpa only [derivative_abs_det] using he

/-- The cellwise Jacobian formula assembled over the entire measurable
busy-period domain. No density or inverse-map assumption is hidden here. -/
theorem physical_map_of_cell_weights {m : ℕ} {s : Set (Space m)}
    (hs : MeasurableSet s) (hGood : ∀ x ∈ s, PSVirtualClock.VirtualGood x)
    (weight : Space m → ENNReal)
    (hWeight : ∀ (p : Code m) x, x ∈ s → x ∈ cell p →
      weight x = ENNReal.ofReal (∏ i, (activeCount p i : ℝ))) :
    Measure.map PSVirtualClock.physical
      (((volume : Measure (Space m)).restrict s).withDensity weight) =
      volume.restrict (PSVirtualClock.physical '' s) := by
  classical
  let branch (p : Code m) := s ∩ cell p
  have hMeas (p : Code m) : MeasurableSet (branch p) := hs.inter (measurableSet_cell p)
  have hUnion : (⋃ p : Code m, branch p) = s := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, hx⟩; exact hx.1
    · intro hx
      obtain ⟨p, hp⟩ := exists_cell x
      exact ⟨p, hx, hp⟩
  have hDis : Pairwise (fun p q : Code m => Disjoint (branch p) (branch q)) := by
    intro p q hpq
    exact (cells_disjoint hpq).mono Set.inter_subset_right Set.inter_subset_right
  have hInj : Set.InjOn PSVirtualClock.physical s :=
    fun x hx y hy he => PSVirtualClock.physical_injective (hGood x hx) (hGood y hy) he
  have hImageMeas (p : Code m) : MeasurableSet (PSVirtualClock.physical '' branch p) :=
    (hMeas p).image_of_continuousOn_injOn (PSVirtualClock.continuous_physical m).continuousOn
      (hInj.mono Set.inter_subset_left)
  have hImageDis : Pairwise (fun p q : Code m =>
      Disjoint (PSVirtualClock.physical '' branch p) (PSVirtualClock.physical '' branch q)) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
    have heq := hInj hz.1 hx.1 he
    subst z
    exact Set.disjoint_left.mp (hDis hpq) hx hz
  have hBranch (p : Code m) :
      Measure.map PSVirtualClock.physical
        (((volume : Measure (Space m)).restrict (branch p)).withDensity weight) =
        volume.restrict (PSVirtualClock.physical '' branch p) := by
    have hEq : weight =ᵐ[(volume : Measure (Space m)).restrict (branch p)]
        (fun _ => ENNReal.ofReal (∏ i, (activeCount p i : ℝ))) := by
      filter_upwards [ae_restrict_mem (hMeas p)] with x hx
      exact hWeight p x hx.1 hx.2
    rw [withDensity_congr_ae hEq]
    exact physical_cell_map p (hMeas p) Set.inter_subset_right (fun x hx => hGood x hx.1)
  have hRestrict : (volume : Measure (Space m)).restrict s =
      Measure.sum (fun p : Code m => volume.restrict (branch p)) := by
    rw [← Measure.restrict_iUnion hDis hMeas, hUnion]
  rw [hRestrict]
  rw [withDensity_sum]
  rw [Measure.map_sum (PSVirtualClock.continuous_physical m).measurable.aemeasurable]
  simp_rw [hBranch]
  have hTarget := (Measure.restrict_iUnion (μ := (volume : Measure (Space m)))
    hImageDis hImageMeas).symm
  rw [← Set.image_iUnion, hUnion] at hTarget
  exact hTarget

/-- Number of already present unit jobs still alive at a virtual birth. -/
def aliveBefore {m : ℕ} (x : Space m) (i : Fin m) : ℕ :=
  (if x i < 1 then 1 else 0) +
    ∑ j : Fin m with j < i, if x i - x j < 1 then 1 else 0

theorem activeCount_eq {m : ℕ} {p : Code m} {x : Space m} (hx : x ∈ cell p) (i : Fin m) :
    activeCount p i = aliveBefore x i := by
  classical
  have hroot : (p i none = true) ↔ x i < 1 := (hx i none).symm
  have hterm (j : Fin m) : (p i (some j) = true) ↔ x i - x j < 1 := (hx i (some j)).symm
  simp only [activeCount, aliveBefore, hroot, hterm]

theorem continuous_lastOrZero (m : ℕ) : Continuous (PSVirtualClock.lastOrZero : Space m → ℝ) := by
  cases m with
  | zero => exact continuous_const
  | succ m => exact continuous_apply (Fin.last m)

theorem isOpen_virtualGood (m : ℕ) : IsOpen {x : Space m | PSVirtualClock.VirtualGood x} := by
  induction m with
  | zero => simpa only [PSVirtualClock.VirtualGood, Set.ofPred_true] using isOpen_univ
  | succ m ih =>
      let initialPart : Space (m + 1) → Space m := fun x i => x i.castSucc
      have hc : Continuous initialPart := by unfold initialPart; fun_prop
      have hl := (continuous_lastOrZero m).comp hc
      exact (ih.preimage hc).inter ((isOpen_lt hl (continuous_apply (Fin.last m))).inter
        (isOpen_lt (continuous_apply (Fin.last m)) (hl.add continuous_const)))

/-- The complete concrete PS physical/virtual clock change of variables.
Its density is the product of the actual active-job counts. -/
theorem physical_map_active_density (m : ℕ) :
    Measure.map PSVirtualClock.physical
      (((volume : Measure (Space m)).restrict {x | PSVirtualClock.VirtualGood x}).withDensity
        (fun x => ENNReal.ofReal (∏ i, (aliveBefore x i : ℝ)))) =
      volume.restrict {a | PSVirtualClock.PhysicalGood a} := by
  rw [← PSVirtualClock.physical_image m]
  apply physical_map_of_cell_weights (isOpen_virtualGood m).measurableSet (fun _ hx => hx)
  intro p x hx hc
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by rw [activeCount_eq hc i])
end ButterflyQueues.PSClockCells