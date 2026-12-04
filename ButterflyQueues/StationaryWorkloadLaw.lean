module
public import ButterflyQueues.StreamTimeCut

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ButterflyQueues.TailCoupling

noncomputable def bilateralWorkload (a d : ℤ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ i : ℤ, if a i ≤ t then ENNReal.ofReal (d i - t) else 0

theorem bilateralWorkload_at_cut (a : TwoSidedMerge.Stream) (d : ℤ → ℝ)
    (hMono : Monotone d) (t : ℝ) :
    bilateralWorkload a.time d t = ENNReal.ofReal (d (timeCut a.time t - 1) - t) := by
  let c := timeCut a.time t
  have hPast : a.time (c - 1) ≤ t := by
    apply le_of_not_gt
    intro h
    have hIndex := (timeCut_spec a t (c - 1)).mp h
    dsimp [c] at hIndex
    omega
  apply le_antisymm
  · apply iSup_le
    intro i
    split_ifs with hi
    · have hIndex : i ≤ c - 1 := by
        by_contra hNot
        have hFuture := (timeCut_spec a t i).mpr (by dsimp [c] at *; omega)
        linarith
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hMono hIndex) t)
    · exact zero_le
  · have h := le_iSup (fun i : ℤ => if a.time i ≤ t then ENNReal.ofReal (d i - t) else 0) (c - 1)
    change ENNReal.ofReal (d (c - 1) - t) ≤
      ⨆ i : ℤ, if a.time i ≤ t then ENNReal.ofReal (d i - t) else 0
    simpa only [ite_eq_left hPast] using h

theorem bilateralWorkload_ne_top (a : TwoSidedMerge.Stream) (d : ℤ → ℝ)
    (hMono : Monotone d) (t : ℝ) : bilateralWorkload a.time d t ≠ ⊤ := by
  rw [bilateralWorkload_at_cut a d hMono t]
  exact ENNReal.ofReal_ne_top

theorem measurable_bilateralWorkload {Ω : Type*} [MeasurableSpace Ω]
    (a d : Ω → ℤ → ℝ) (ha : ∀ i, Measurable (fun ω => a ω i))
    (hd : ∀ i, Measurable (fun ω => d ω i)) (t : ℝ) :
    Measurable (fun ω => bilateralWorkload (a ω) (d ω) t) := by
  apply Measurable.iSup
  intro i
  exact Measurable.ite (measurableSet_le (ha i) measurable_const)
    (ENNReal.measurable_ofReal.comp ((hd i).sub_const t)) measurable_const

theorem bilateralWorkload_covariance (a d : ℤ → ℝ) (k : ℤ) (h t : ℝ) :
    bilateralWorkload (fun i => a (i + k) + h) (fun i => d (i + k) + h) (t + h) =
      bilateralWorkload a d t := by
  have hTerm (i : ℤ) :
      (if a (i + k) + h ≤ t + h then ENNReal.ofReal (d (i + k) + h - (t + h)) else 0) =
        (if a (i + k) ≤ t then ENNReal.ofReal (d (i + k) - t) else 0) := by
    simp only [add_le_add_iff_right, add_sub_add_right_eq_sub]
  dsimp only [bilateralWorkload]
  simp_rw [hTerm]
  apply le_antisymm
  · exact iSup_le (fun i => le_iSup
      (fun j : ℤ => if a j ≤ t then ENNReal.ofReal (d j - t) else 0) (i + k))
  · apply iSup_le
    intro i
    have h := le_iSup
      (fun j : ℤ => if a (j + k) ≤ t then ENNReal.ofReal (d (j + k) - t) else 0) (i - k)
    simpa only [sub_add_cancel] using h

/-- A common measure-preserving real-time shift gives a stationary joint
workload law for any collection of queues; no independence between them is used. -/
theorem joint_bilateralWorkload_identDistrib {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (a d : Ω → ι → ℤ → ℝ)
    (ha : ∀ v i, Measurable (fun ω => a ω v i))
    (hd : ∀ v i, Measurable (fun ω => d ω v i))
    (shift : ℝ → Ω → Ω) (hShift : ∀ h, MeasurePreserving (shift h) μ μ)
    (offset : ℝ → Ω → ι → ℤ)
    (hA : ∀ h ω v i, a (shift h ω) v i = a ω v (i + offset h ω v) + h)
    (hD : ∀ h ω v i, d (shift h ω) v i = d ω v (i + offset h ω v) + h)
    (t : ℝ) :
    IdentDistrib (fun ω => fun v => bilateralWorkload (a ω v) (d ω v) t)
      (fun ω => fun v => bilateralWorkload (a ω v) (d ω v) 0) μ μ := by
  let observe := fun ω => fun v => bilateralWorkload (a ω v) (d ω v) 0
  have hm : Measurable observe := measurable_pi_iff.mpr (fun v =>
    measurable_bilateralWorkload _ _ (ha v) (hd v) 0)
  have hCov : (fun ω => observe (shift (-t) ω)) =
      fun ω => fun v => bilateralWorkload (a ω v) (d ω v) t := by
    funext ω v
    have hArrival : a (shift (-t) ω) v = fun i => a ω v (i + offset (-t) ω v) - t := by
      funext i
      simpa only [sub_eq_add_neg] using hA (-t) ω v i
    have hDeparture : d (shift (-t) ω) v = fun i => d ω v (i + offset (-t) ω v) - t := by
      funext i
      simpa only [sub_eq_add_neg] using hD (-t) ω v i
    dsimp only [observe]
    rw [hArrival, hDeparture]
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      bilateralWorkload_covariance (a ω v) (d ω v) (offset (-t) ω v) (-t) t
  rw [← hCov]
  refine ⟨(hm.comp (hShift (-t)).measurable).aemeasurable, hm.aemeasurable, ?_⟩
  change μ.map (observe ∘ shift (-t)) = μ.map observe
  rw [← Measure.map_map hm (hShift (-t)).measurable, (hShift (-t)).map_eq]

theorem finite_workload_eq_bilateral (a : TwoSidedMerge.Stream) (d : ℤ → ℝ)
    (hMono : Monotone d)
    (hRec : ∀ i, d (i + 1) = max (a.time (i + 1)) (d i) + 1)
    (t : ℝ) (ht : 0 ≤ t) :
    queueWorkload (fun n : ℕ => a.time (timeCut a.time 0 + (n : ℤ)))
      (max 0 (d (timeCut a.time 0 - 1))) t = bilateralWorkload a.time d t := by
  let c := timeCut a.time 0
  let clearance := max 0 (d (c - 1))
  let future := fun n : ℕ => a.time (c + (n : ℤ))
  let oldAtom := fun i : ℤ => if a.time i ≤ t then ENNReal.ofReal (d i - t) else 0
  let newAtom := fun n : ℕ => if future n ≤ t then
    ENNReal.ofReal (FifoInitialState.departure future clearance n - t) else 0
  have hFuture : ∀ n : ℕ, 0 ≤ a.time (c + (n : ℤ)) := by
    intro n
    exact le_of_lt ((timeCut_spec a 0 _).mpr (by dsimp [c]; omega))
  have hDeparture (n : ℕ) : FifoInitialState.departure future clearance n = d (c + (n : ℤ)) :=
    bilateral_departure_restriction a.time d hRec c hFuture n
  have hAtom (n : ℕ) : newAtom n = oldAtom (c + (n : ℤ)) := by
    dsimp only [newAtom, oldAtom, future]
    rw [hDeparture]
  have hPast : a.time (c - 1) ≤ 0 := by
    apply le_of_not_gt
    intro h
    have hIndex := (timeCut_spec a 0 (c - 1)).mp h
    dsimp [c] at hIndex
    omega
  have hInitial : ENNReal.ofReal (clearance - t) ≤ ⨆ i, oldAtom i := by
    by_cases hNonpos : d (c - 1) ≤ 0
    · have hClear : clearance = 0 := max_eq_left hNonpos
      rw [hClear, ENNReal.ofReal_eq_zero.mpr (by linarith)]
      exact zero_le
    · have hClear : clearance = d (c - 1) := max_eq_right (le_of_not_ge hNonpos)
      rw [hClear]
      have hBound := le_iSup oldAtom (c - 1)
      simpa only [oldAtom, ite_eq_left (hPast.trans ht)] using hBound
  change max (ENNReal.ofReal (clearance - t)) (⨆ n, newAtom n) = ⨆ i, oldAtom i
  apply le_antisymm
  · apply max_le hInitial
    exact iSup_le (fun n => (hAtom n).le.trans (le_iSup oldAtom (c + (n : ℤ))))
  · apply iSup_le
    intro i
    by_cases hOld : i < c
    · have hIndex : i ≤ c - 1 := by omega
      have hDepartureBound := (hMono hIndex).trans (le_max_right 0 (d (c - 1)))
      dsimp only [oldAtom]
      split_ifs
      · exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right hDepartureBound t)).trans (le_max_left _ _)
      · exact zero_le
    · let n := (i - c).toNat
      have hIndex : c + (n : ℤ) = i := by dsimp [n]; omega
      have hBound := (le_iSup newAtom n).trans
        (le_max_right (ENNReal.ofReal (clearance - t)) (⨆ j, newAtom j))
      rw [hAtom, hIndex] at hBound
      exact hBound

end ButterflyQueues.TailCoupling
