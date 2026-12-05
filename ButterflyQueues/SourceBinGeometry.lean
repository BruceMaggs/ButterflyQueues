module
public import ButterflyQueues.SourceOccupiedBins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.SourceBinGeometry
open BilateralRenewal

theorem finset_positive_lower_bound {E : Type*} (S : Finset E) (f : E → ℝ) :
    (∀ i ∈ S, 0 < f i) → ∃ δ, 0 < δ ∧ ∀ i ∈ S, δ ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    intro h
    obtain ⟨δ, hδ, hBound⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨min δ (f i), lt_min hδ (h i (Finset.mem_insert_self i S)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hBound j hj)

/-- Finitely many distinct points in a bounded window admit a positive
cell width below which no cell contains two points. -/
theorem finite_small_cells {E : Type*} (times : E → ℝ) (hInjective : Function.Injective times)
    (a b : ℝ) (hFinite : Set.Finite {i | a ≤ times i ∧ times i ≤ b}) :
    ∃ δ, 0 < δ ∧ ∀ lo hi, a ≤ lo → hi ≤ b → hi - lo < δ →
      ∀ i j, times i ∈ Set.Ioc lo hi → times j ∈ Set.Ioc lo hi → i = j := by
  classical
  let H := hFinite.toFinset
  let pairs := (H.product H).filter (fun pair => pair.1 ≠ pair.2)
  obtain ⟨δ, hδ, hBound⟩ := finset_positive_lower_bound pairs
    (fun pair => |times pair.1 - times pair.2|) (by
      intro pair hp
      have hNe := (Finset.mem_filter.mp hp).2
      exact abs_pos.mpr (fun he => hNe (hInjective (sub_eq_zero.mp he))))
  refine ⟨δ, hδ, ?_⟩
  intro lo hi hLo hHi hWidth i j hiCell hjCell
  by_contra hNe
  have hiH : i ∈ H := hFinite.mem_toFinset.mpr ⟨hLo.trans hiCell.1.le, hiCell.2.trans hHi⟩
  have hjH : j ∈ H := hFinite.mem_toFinset.mpr ⟨hLo.trans hjCell.1.le, hjCell.2.trans hHi⟩
  have hPair : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiH, hjH⟩, hNe⟩
  have hSeparation := hBound (i, j) hPair
  have hAbs : |times i - times j| < hi - lo := abs_lt.mpr ⟨by linarith [hiCell.1, hjCell.2],
    by linarith [hiCell.2, hjCell.1]⟩
  linarith

/-- This separation property holds for each actual positive-gap regular
source realization; no global lower bound on exponential gaps is assumed. -/
theorem source_small_cells (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot)
    (phase a b : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ lo hi, a ≤ lo → hi ≤ b → hi - lo < δ →
      ∀ i j, anchor gaps i - phase ∈ Set.Ioc lo hi →
        anchor gaps j - phase ∈ Set.Ioc lo hi → i = j := by
  have hStrict : StrictMono (anchor gaps) := strictMono_int_of_lt_succ (fun i => by
    rw [anchor_succ]
    exact lt_add_of_pos_right _ (hGaps i))
  apply finite_small_cells (fun i => anchor gaps i - phase)
    (fun i j he => hStrict.injective (by linarith)) a b
  exact bounded_indices_finite gaps hFuture hPast phase a b

/-- A simple source cell with at most one arrival has mass zero or one. -/
theorem cell_mass_zero_or_one (gaps : Gaps) (phase lo hi : ℝ)
    (hUnique : ∀ i j, anchor gaps i - phase ∈ Set.Ioc lo hi →
      anchor gaps j - phase ∈ Set.Ioc lo hi → i = j) :
    state (gaps, phase) (Set.Ioc lo hi) = 0 ∨ state (gaps, phase) (Set.Ioc lo hi) = 1 := by
  classical
  simp only [state, Measure.sum_apply _ measurableSet_Ioc]
  by_cases hExists : ∃ i, anchor gaps i - phase ∈ Set.Ioc lo hi
  · right
    obtain ⟨i, hiCell⟩ := hExists
    rw [tsum_eq_single i]
    · simp [Measure.dirac_apply', measurableSet_Ioc, hiCell]
    · intro j hji
      have hjCell : anchor gaps j - phase ∉ Set.Ioc lo hi := fun hj => hji (hUnique j i hj hiCell)
      simp [Measure.dirac_apply', measurableSet_Ioc, hjCell]
  · left
    apply tsum_eq_zero_iff.mpr
    intro i
    have hiCell : anchor gaps i - phase ∉ Set.Ioc lo hi := fun hi => hExists ⟨i, hi⟩
    simp [Measure.dirac_apply', measurableSet_Ioc, hiCell]

theorem measure_Ioc_adjacent (μ : Measure ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    μ (Set.Ioc a b) + μ (Set.Ioc b c) = μ (Set.Ioc a c) := by
  have hd : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge hx.2 hy.1)
  have hu : Set.Ioc a b ∪ Set.Ioc b c = Set.Ioc a c := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans hbc⟩
      · exact ⟨hab.trans_lt h.1, h.2⟩
    · intro h
      by_cases hx : x ≤ b
      · exact Or.inl ⟨h.1, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, h.2⟩
  rw [← measure_union hd measurableSet_Ioc, hu]

theorem interval_mass_sum (μ : Measure ℝ) (grid : ℕ → ℝ) (hGrid : Monotone grid) (N : ℕ) :
    (∑ i ∈ Finset.range N, μ (Set.Ioc (grid i) (grid (i + 1)))) = μ (Set.Ioc (grid 0) (grid N)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact measure_Ioc_adjacent μ (hGrid (Nat.zero_le n)) (hGrid (Nat.le_succ n))

attribute [local instance] Classical.propDecidable

theorem occupiedCount_eq_sum (N : ℕ) (a width : ℝ) (events : Measure ℝ) :
    SourceOccupiedBins.occupiedCount N a width events =
      ∑ i : Fin N, if SourceOccupiedBins.occupied a width i.val events then 1 else 0 := by
  classical
  have hSet : SourceOccupiedBins.occupiedSet N a width events =
      (↑(Finset.univ.filter (fun i : Fin N => SourceOccupiedBins.occupied a width i.val events)) : Set (Fin N)) := by
    ext i
    simp [SourceOccupiedBins.occupiedSet]
  change (SourceOccupiedBins.occupiedSet N a width events).ncard = _
  rw [hSet, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- In a simple finite cell partition, summing the cell masses is the same
as counting the occupied cells. -/
theorem occupiedCount_cast_eq_mass_sum (N : ℕ) (a width : ℝ) (events : Measure ℝ)
    (hUnit : ∀ i < N, events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i) = 0 ∨
      events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i) = 1) :
    (SourceOccupiedBins.occupiedCount N a width events : ℝ≥0∞) =
      ∑ i : Fin N, events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i.val) := by
  classical
  rw [occupiedCount_eq_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases hUnit i.val i.isLt with hz | ho
  · simp [SourceOccupiedBins.occupied, hz]
  · simp [SourceOccupiedBins.occupied, ho]
theorem count_eq_occupied_of_unit_cells (events : Measure ℝ) (N : ℕ) (a width : ℝ)
    (hWidth : 0 ≤ width)
    (hBoundary : ∀ i < N, events {SourceOccupiedBins.grid a width (i + 1)} = 0)
    (hUnit : ∀ i < N, events (Set.Ioc (SourceOccupiedBins.grid a width i)
      (SourceOccupiedBins.grid a width (i + 1))) = 0 ∨
      events (Set.Ioc (SourceOccupiedBins.grid a width i) (SourceOccupiedBins.grid a width (i + 1))) = 1) :
    events (Set.Ioc a (a + (N : ℝ) * width)) =
      (SourceOccupiedBins.occupiedCount N a width events : ℝ≥0∞) := by
  have hCell (i : ℕ) (hi : i < N) :
      events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i) =
      events (Set.Ioc (SourceOccupiedBins.grid a width i) (SourceOccupiedBins.grid a width (i + 1))) :=
    measure_congr (Ioo_ae_eq_Ioc' (hBoundary i hi))
  have hUnitOpen (i : ℕ) (hi : i < N) :
      events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i) = 0 ∨
      events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i) = 1 := by
    rw [hCell i hi]
    exact hUnit i hi
  symm
  calc
    _ = ∑ i : Fin N, events (OrderedSourceCounts.window (SourceOccupiedBins.grid a width) i.val) :=
      occupiedCount_cast_eq_mass_sum N a width events hUnitOpen
    _ = ∑ i : Fin N, events (Set.Ioc (SourceOccupiedBins.grid a width i.val)
        (SourceOccupiedBins.grid a width (i.val + 1))) :=
      Finset.sum_congr rfl (fun i _ => hCell i.val i.isLt)
    _ = events (Set.Ioc a (a + (N : ℝ) * width)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => events (Set.Ioc (SourceOccupiedBins.grid a width i)
          (SourceOccupiedBins.grid a width (i + 1)))) N,
        interval_mass_sum events _ (SourceOccupiedBins.grid_monotone a width hWidth)]
      simp only [SourceOccupiedBins.grid, Nat.cast_zero, zero_mul, add_zero]

/-- On each regular positive-gap source realization, sufficiently fine
occupied-bin counts equal the actual interval count. The only extra premise
excludes deterministic grid endpoints, a property already proved almost surely. -/
theorem eventually_count_eq_occupied (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot)
    (phase a : ℝ) (T : ℝ≥0)
    (hBoundary : ∀ N i : ℕ, state (gaps, phase)
      {SourceOccupiedBins.grid a ((T : ℝ) / N) (i + 1)} = 0) :
    ∀ᶠ N : ℕ in atTop, state (gaps, phase) (Set.Ioc a (a + T)) =
      (SourceOccupiedBins.occupiedCount N a ((T : ℝ) / N) (state (gaps, phase)) : ℝ≥0∞) := by
  obtain ⟨δ, hδ, hUnique⟩ := source_small_cells gaps hGaps hFuture hPast phase a (a + T)
  have hLimit : Tendsto (fun N : ℕ => (T : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hLimit.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℕ)] with N hSmall hN
  let w : ℝ := (T : ℝ) / N
  have hw : 0 ≤ w := div_nonneg (NNReal.coe_nonneg T) (Nat.cast_nonneg N)
  have hTotal : (N : ℝ) * w = (T : ℝ) := by
    dsimp [w]
    field_simp
  have hUnit (i : ℕ) (hi : i < N) :
      state (gaps, phase) (Set.Ioc (SourceOccupiedBins.grid a w i) (SourceOccupiedBins.grid a w (i + 1))) = 0 ∨
      state (gaps, phase) (Set.Ioc (SourceOccupiedBins.grid a w i) (SourceOccupiedBins.grid a w (i + 1))) = 1 := by
    have hLo : a ≤ SourceOccupiedBins.grid a w i := by
      change a ≤ a + (i : ℝ) * w
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hw)
    have hHi : SourceOccupiedBins.grid a w (i + 1) ≤ a + T := by
      have hiReal : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      simp only [SourceOccupiedBins.grid, Nat.cast_add, Nat.cast_one]
      nlinarith
    have hLength : SourceOccupiedBins.grid a w (i + 1) - SourceOccupiedBins.grid a w i < δ := by
      simp only [SourceOccupiedBins.grid, Nat.cast_add, Nat.cast_one]
      dsimp [w]
      nlinarith
    apply cell_mass_zero_or_one
    exact hUnique _ _ hLo hHi hLength
  have h := count_eq_occupied_of_unit_cells (state (gaps, phase)) N a w hw
    (fun i _ => hBoundary N i) hUnit
  simpa only [hTotal] using h
end ButterflyQueues.SourceBinGeometry
