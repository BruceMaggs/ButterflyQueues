module
public import ButterflyQueues.OrderedNatPoints
public import ButterflyQueues.MergeRate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.NatMergePoints
open FiniteCountingWindows

theorem count_at_cut {a : ℕ → ℝ} (ha : Monotone a) (T : ℝ) (K : ℕ)
    (hLow : ∀ n < K, a n ≤ T) (hHigh : T < a K) : natMeasure a (Iic T) = (K : ℝ≥0∞) := by
  apply le_antisymm (OrderedNatPoints.count_upper ha T K hHigh)
  by_cases hK : K = 0
  · simp only [hK, Nat.cast_zero]; exact bot_le
  · have h := (OrderedNatPoints.count_lower ha (K - 1)).trans
      (measure_mono (show Iic (a (K - 1)) ⊆ Iic T from fun _ hx => hx.trans (hLow _ (by omega))))
    convert h using 1
    have hKN : K - 1 + 1 = K := by omega
    exact_mod_cast hKN.symm

theorem merge_cut {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) (T : ℝ) (u v : ℕ)
    (hAP : ∀ n < u, a n ≤ T) (hBP : ∀ n < v, b n ≤ T)
    (hAU : T < a u) (hBV : T < b v) :
    (∀ n < u + v, mergeArrivals a b n ≤ T) ∧ T < mergeArrivals a b (u + v) := by
  have hMono := mergeArrivals_monotone a b ha hb
  refine ⟨?_, (lt_min hAU hBV).trans_le (min_le_mergeArrivals a b u v)⟩
  intro n hn
  by_cases hu : u = 0
  · subst u
    exact (mergeArrivals_le_right a b hb n).trans (hBP n (by omega))
  by_cases hv : v = 0
  · subst v
    exact (mergeArrivals_le_left a b ha n).trans (hAP n (by omega))
  have h := mergeArrivals_le_max a b ha hb (u - 1) (v - 1)
  rw [show u - 1 + (v - 1) + 1 = u + v - 1 by omega] at h
  exact (hMono (show n ≤ u + v - 1 by omega)).trans
    (h.trans (max_le (hAP _ (by omega)) (hBP _ (by omega))))

theorem counts_eq {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (hFA : Tendsto a atTop atTop) (hFB : Tendsto b atTop atTop) (T : ℝ) :
    natMeasure (mergeArrivals a b) (Iic T) = natMeasure a (Iic T) + natMeasure b (Iic T) := by
  have hA : ∃ n, T < a n := (hFA.eventually (eventually_gt_atTop T)).exists
  have hB : ∃ n, T < b n := (hFB.eventually (eventually_gt_atTop T)).exists
  let u := Nat.find hA
  let v := Nat.find hB
  have hAP : ∀ n < u, a n ≤ T := fun n hn => le_of_not_gt (Nat.find_min hA hn)
  have hBP : ∀ n < v, b n ≤ T := fun n hn => le_of_not_gt (Nat.find_min hB hn)
  have hAU : T < a u := Nat.find_spec hA
  have hBV : T < b v := Nat.find_spec hB
  obtain ⟨hMP, hMN⟩ := merge_cut ha hb T u v hAP hBP hAU hBV
  rw [count_at_cut (mergeArrivals_monotone a b ha hb) T (u + v) hMP hMN,
    count_at_cut ha T u hAP hAU, count_at_cut hb T v hBP hBV, Nat.cast_add]

theorem left_count_finite {a : ℕ → ℝ} (ha : Monotone a)
    (hFA : Tendsto a atTop atTop) (T : ℝ) : natMeasure a (Iic T) < ⊤ := by
  obtain ⟨n, hn⟩ := (hFA.eventually (eventually_gt_atTop T)).exists
  exact lt_of_le_of_lt (OrderedNatPoints.count_upper ha T n hn) (ENNReal.natCast_lt_top n)

theorem future {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (hFA : Tendsto a atTop atTop) (hFB : Tendsto b atTop atTop) :
    Tendsto (mergeArrivals a b) atTop atTop := by
  apply tendsto_atTop.2
  intro T
  obtain ⟨u, hu⟩ := (hFA.eventually (eventually_ge_atTop T)).exists
  obtain ⟨v, hv⟩ := (hFB.eventually (eventually_ge_atTop T)).exists
  filter_upwards [eventually_ge_atTop (u + v)] with n hn
  exact (le_min hu hv).trans ((min_le_mergeArrivals a b u v).trans
    (mergeArrivals_monotone a b ha hb hn))

/-- The actual chronological merge adds its two input point measures.
Ties consume two events, so multiplicities are preserved. -/
theorem points_eq {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (hFA : Tendsto a atTop atTop) (hFB : Tendsto b atTop atTop) :
    natMeasure (mergeArrivals a b) = natMeasure a + natMeasure b := by
  have hCounts (T : ℝ) : natMeasure (mergeArrivals a b) (Iic T) =
      (natMeasure a + natMeasure b) (Iic T) := by
    rw [Measure.add_apply, counts_eq ha hb hFA hFB T]
  have hFinite (T : ℝ) : natMeasure (mergeArrivals a b) (Iic T) < ⊤ := by
    rw [counts_eq ha hb hFA hFB T]
    exact ENNReal.add_lt_top.mpr ⟨left_count_finite ha hFA T, left_count_finite hb hFB T⟩
  apply Measure.ext_of_Ioc'
  · intro s t hst
    exact (lt_of_le_of_lt (measure_mono (show Ioc s t ⊆ Iic t from fun _ hx => hx.2)) (hFinite t)).ne
  · intro s t hst
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hst.le) nullMeasurableSet_Iic,
      measure_sdiff (Iic_subset_Iic.mpr hst.le) nullMeasurableSet_Iic, hCounts s, hCounts t]
    · rw [← hCounts s]; exact (hFinite s).ne
    · exact (hFinite s).ne
end ButterflyQueues.NatMergePoints
