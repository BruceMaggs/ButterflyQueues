module
public import ButterflyQueues.CycleStationarity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal

namespace ButterflyQueues.BilateralRenewal

abbrev Gaps := ℤ → ℝ≥0

def anchor (gaps : Gaps) : ℤ → ℝ
  | .ofNat n => ∑ k ∈ Finset.range n, (gaps (k : ℤ) : ℝ)
  | .negSucc n => -∑ k ∈ Finset.range (n + 1), (gaps (-1 - (k : ℤ)) : ℝ)

@[simp] theorem anchor_zero (gaps : Gaps) : anchor gaps 0 = 0 := by simp [anchor]

theorem anchor_nat (gaps : Gaps) (n : ℕ) :
    anchor gaps (n : ℤ) = ∑ k ∈ Finset.range n, (gaps (k : ℤ) : ℝ) := by rfl

theorem anchor_neg_nat (gaps : Gaps) (n : ℕ) :
    anchor gaps (-(n : ℤ)) = -∑ k ∈ Finset.range n, (gaps (-1 - (k : ℤ)) : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
      rw [show -((n + 1 : ℕ) : ℤ) = Int.negSucc n by omega]
      rfl

theorem anchor_succ (gaps : Gaps) (i : ℤ) :
    anchor gaps (i + 1) = anchor gaps i + (gaps i : ℝ) := by
  cases i with
  | ofNat n =>
      rw [show (Int.ofNat n) + 1 = Int.ofNat (n + 1) by
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]]
      simp [anchor, Finset.sum_range_succ]
  | negSucc n =>
      cases n with
      | zero => norm_num [anchor]
      | succ n =>
          rw [show (Int.negSucc (n + 1)) + 1 = Int.negSucc n by omega]
          simp only [anchor, Finset.sum_range_succ]
          rw [show -1 - ((n + 1 : ℕ) : ℤ) = Int.negSucc (n + 1) by omega]
          ring

theorem anchor_monotone (gaps : Gaps) : Monotone (anchor gaps) := by
  apply monotone_int_of_le_succ
  intro i
  rw [anchor_succ]
  exact le_add_of_nonneg_right (NNReal.coe_nonneg _)

theorem anchor_unique (gaps : Gaps) (f : ℤ → ℝ) (hZero : f 0 = 0)
    (hStep : ∀ i, f (i + 1) = f i + (gaps i : ℝ)) (i : ℤ) : f i = anchor gaps i := by
  induction i using Int.induction_on with
  | zero => rw [hZero, anchor_zero]
  | succ n ih => rw [hStep, anchor_succ, ih]
  | pred n ih =>
      have hF := hStep (-(n : ℤ) - 1)
      have hA := anchor_succ gaps (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hF hA
      linarith

theorem anchor_relabel (gaps : Gaps) (offset i : ℤ) :
    anchor (fun j => gaps (j + offset)) i = anchor gaps (i + offset) - anchor gaps offset := by
  symm
  apply anchor_unique (fun j => gaps (j + offset))
    (fun j => anchor gaps (j + offset) - anchor gaps offset) _ _ i
  · simp
  · intro j
    rw [show j + 1 + offset = (j + offset) + 1 by omega, anchor_succ]
    ring

theorem measurable_anchor (i : ℤ) : Measurable (fun gaps : Gaps => anchor gaps i) := by
  cases i with
  | ofNat n =>
      exact Finset.measurable_sum (Finset.range n) (fun (k : ℕ) _ =>
        measurable_coe_nnreal_real.comp (measurable_pi_apply (k : ℤ)))
  | negSucc n =>
      exact (Finset.measurable_sum (Finset.range (n + 1)) (fun (k : ℕ) _ =>
        measurable_coe_nnreal_real.comp (measurable_pi_apply (-1 - (k : ℤ))))).neg

def advance (gaps : Gaps) : Gaps := fun i => gaps (i + 1)

theorem measurable_advance : Measurable advance := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply (i + 1)

def roof (gaps : Gaps) : ℝ := (gaps 0 : ℝ)

theorem measurable_roof : Measurable roof :=
  measurable_coe_nnreal_real.comp (measurable_pi_apply 0)

theorem roof_nonneg (gaps : Gaps) : 0 ≤ roof gaps := NNReal.coe_nonneg _

noncomputable def state (pair : Gaps × ℝ) : Measure ℝ :=
  Measure.sum (fun i : ℤ => Measure.dirac (anchor pair.1 i - pair.2))

theorem measurable_state : Measurable state := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simp only [state, Measure.sum_apply _ hEvents]
  exact Measurable.tsum (fun i => (Measure.measurable_coe hEvents).comp
    (Measure.measurable_dirac.comp (((measurable_anchor i).comp measurable_fst).sub measurable_snd)))

/-- Moving the observation origin right by `h` moves every event left by `h`. -/
noncomputable def moveOrigin (h : ℝ) (points : Measure ℝ) : Measure ℝ :=
  points.map (fun t => t - h)

theorem measurable_moveOrigin (h : ℝ) : Measurable (moveOrigin h) :=
  Measure.measurable_map _ (measurable_id.sub measurable_const)

theorem moveOrigin_inverse (h : ℝ) (points : Measure ℝ) :
    moveOrigin h (moveOrigin (-h) points) = points := by
  unfold moveOrigin
  have hOut : Measurable (fun t : ℝ => t - h) := measurable_id.sub measurable_const
  have hIn : Measurable (fun t : ℝ => t - -h) := measurable_id.sub measurable_const
  rw [Measure.map_map hOut hIn]
  have hFunction : (fun t : ℝ => t - h) ∘ (fun t : ℝ => t - -h) = id := by
    funext t
    simp
  rw [hFunction, Measure.map_id]

theorem state_phase (gaps : Gaps) (t h : ℝ) :
    state (gaps, t + h) = moveOrigin h (state (gaps, t)) := by
  unfold state moveOrigin
  have hMap : Measurable (fun x : ℝ => x - h) := measurable_id.sub measurable_const
  rw [Measure.map_sum hMap.aemeasurable]
  simp only [Measure.map_dirac' hMap]
  congr 1
  funext i
  congr 1
  ring

def nextLabel : ℤ ≃ ℤ where
  toFun i := i + 1
  invFun i := i - 1
  left_inv := by intro i; change i + 1 - 1 = i; omega
  right_inv := by intro i; change i - 1 + 1 = i; omega

@[simp] theorem nextLabel_apply (i : ℤ) : nextLabel i = i + 1 := by rfl

theorem state_cycle (gaps : Gaps) (t : ℝ) :
    state (gaps, t + roof gaps) = state (advance gaps, t) := by
  have hAnchor : ∀ i : ℤ, anchor (advance gaps) i = anchor gaps (i + 1) - roof gaps := by
    intro i
    have h := anchor_relabel gaps 1 i
    have hRoof : anchor gaps 1 = roof gaps := by
      rw [show (1 : ℤ) = 0 + 1 by omega, anchor_succ, anchor_zero]
      simp [roof]
    rw [hRoof] at h
    exact h
  have hFunction : (fun i : ℤ => Measure.dirac (anchor (advance gaps) i - t)) =
      (fun i : ℤ => Measure.dirac (anchor gaps i - (t + roof gaps))) ∘ nextLabel := by
    funext i
    rw [hAnchor]
    simp only [Function.comp_apply, nextLabel_apply]
    congr 1
    ring
  unfold state
  rw [hFunction, Measure.sum_comp_equiv]

theorem bounded_indices_finite (gaps : Gaps)
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot)
    (phase lo hi : ℝ) :
    Set.Finite {i : ℤ | lo ≤ anchor gaps i - phase ∧ anchor gaps i - phase ≤ hi} := by
  obtain ⟨K, hK⟩ := ((tendsto_atBot.mp hPast) (lo + phase - 1)).exists
  obtain ⟨N, hN⟩ := ((tendsto_atTop.mp hFuture) (hi + phase + 1)).exists
  apply (Set.finite_Icc (-(K : ℤ)) (N : ℤ)).subset
  intro i hI
  constructor
  · by_contra h
    have hLe := anchor_monotone gaps (show i ≤ -(K : ℤ) by omega)
    have hLo : lo ≤ anchor gaps i - phase := hI.1
    linarith
  · by_contra h
    have hLe := anchor_monotone gaps (show (N : ℤ) ≤ i by omega)
    have hHi : anchor gaps i - phase ≤ hi := hI.2
    linarith

theorem state_Icc_ne_top (gaps : Gaps)
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot)
    (phase lo hi : ℝ) : state (gaps, phase) (Set.Icc lo hi) ≠ ⊤ := by
  classical
  have hFinite := bounded_indices_finite gaps hFuture hPast phase lo hi
  rw [state, Measure.sum_apply _ measurableSet_Icc]
  rw [tsum_eq_sum (s := hFinite.toFinset) (fun i hOutside => ?_)]
  · exact ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)
  · have hNot : anchor gaps i - phase ∉ Set.Icc lo hi := by
      intro hMem
      exact hOutside (hFinite.mem_toFinset.mpr hMem)
    simp [Measure.dirac_apply', measurableSet_Icc, hNot]

end ButterflyQueues.BilateralRenewal
