module
public import ButterflyQueues.OrderedSourceCounts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.SourceOccupiedBins
open OrderedSourceCounts

theorem predicate_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Prop) (hp : Measurable p) :
    HasLaw p (bernoulliMeasure True False ⟨μ.real {ω | p ω}, by simp⟩) μ := by
  classical
  letI : Zero Prop := ⟨False⟩
  have hs : MeasurableSet {ω | p ω} := measurableSet_setOfPred.mpr hp
  have h := hasLaw_indicator_bernoulliMeasure (P := μ) True hs.nullMeasurableSet
  convert h using 1
  funext ω
  apply propext
  change p ω ↔ (if p ω then True else False)
  by_cases hω : p ω <;> simp [hω]

def parameter (rate : ℝ≥0) (width : ℝ) (hWidth : 0 ≤ width) : unitInterval :=
  ⟨1 - Real.exp (-(rate : ℝ) * width),
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg rate)) hWidth)), by linarith [Real.exp_pos (-(rate : ℝ) * width)]⟩⟩

def grid (a width : ℝ) (n : ℕ) : ℝ := a + (n : ℝ) * width

def occupied (a width : ℝ) (n : ℕ) (events : Measure ℝ) : Prop :=
  events (window (grid a width) n) ≠ 0

theorem measurable_occupied (a width : ℝ) (n : ℕ) : Measurable (occupied a width n) :=
  measurableSet_setOfPred.mp ((measurableSet_eq_fun
    (Measure.measurable_coe (measurableSet_window (grid a width) n)) measurable_const).compl)

theorem grid_monotone (a width : ℝ) (hWidth : 0 ≤ width) : Monotone (grid a width) := by
  intro m n h
  change a + (m : ℝ) * width ≤ a + (n : ℝ) * width
  gcongr

theorem occupied_independent {rate : ℝ≥0} (hr : 0 < rate) (a width : ℝ) (hWidth : 0 ≤ width) :
    iIndepFun (occupied a width) (EquilibriumExponential.sourceLaw rate) :=
  (counts_independent hr (grid a width) (grid_monotone a width hWidth)).comp (fun _ x => x ≠ 0)
    (fun _ => measurableSet_setOfPred.mp ((measurableSet_singleton (0 : ℝ≥0∞)).compl))

theorem occupied_law {rate : ℝ≥0} (hr : 0 < rate) (a width : ℝ) (hWidth : 0 ≤ width) (n : ℕ) :
    HasLaw (occupied a width n) (bernoulliMeasure True False (parameter rate width hWidth))
      (EquilibriumExponential.sourceLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hVoid : (EquilibriumExponential.sourceLaw rate)
      {events | events (window (grid a width) n) = 0} =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * width)) := by
    have hEnd : grid a width (n + 1) = grid a width n + width := by simp [grid]; ring
    simpa only [window, hEnd] using
      ExponentialVoidLaw.source_interval_void_shifted hr (grid a width n) width hWidth
  have hEmpty : MeasurableSet {events : Measure ℝ | events (window (grid a width) n) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_window _ _)) measurable_const
  have hProb : (EquilibriumExponential.sourceLaw rate).real {events | occupied a width n events} =
      1 - Real.exp (-(rate : ℝ) * width) := by
    change (EquilibriumExponential.sourceLaw rate).real
      ({events : Measure ℝ | events (window (grid a width) n) = 0}ᶜ) = _
    rw [probReal_compl_eq_one_sub hEmpty]
    unfold Measure.real
    rw [hVoid, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hp : (⟨(EquilibriumExponential.sourceLaw rate).real {events | occupied a width n events},
      by simp⟩ : unitInterval) = parameter rate width hWidth := Subtype.ext hProb
  rw [← hp]
  exact predicate_law _ _ (measurable_occupied a width n)

def occupiedSet (N : ℕ) (a width : ℝ) (events : Measure ℝ) : Set (Fin N) :=
  {i | occupied a width i.val events}

theorem measurable_occupiedSet (N : ℕ) (a width : ℝ) : Measurable (occupiedSet N a width) :=
  MeasurableEquiv.setOfPred.measurable.comp
    (measurable_pi_iff.mpr (fun i : Fin N => measurable_occupied a width i.val))

/-- The entire occupied-bin subset has the product Bernoulli law, proved
from mutual count independence and the concrete source void probabilities. -/
theorem occupiedSet_law {rate : ℝ≥0} (hr : 0 < rate) (N : ℕ) (a width : ℝ) (hWidth : 0 ≤ width) :
    HasLaw (occupiedSet N a width)
      (setBernoulli (Set.univ : Set (Fin N)) (parameter rate width hWidth))
      (EquilibriumExponential.sourceLaw rate) := by
  have hi := (occupied_independent hr a width hWidth).precomp (Fin.val_injective (n := N))
  have hJoint := hi.map_fun_eq_infinitePi_map (fun i : Fin N => measurable_occupied a width i.val)
  simp_rw [(occupied_law hr a width hWidth _).map_eq] at hJoint
  refine ⟨(measurable_occupiedSet N a width).aemeasurable, ?_⟩
  rw [setBernoulli_eq_map]
  simp only [Set.mem_univ]
  have hSetMeas : Measurable (fun p : Fin N → Prop => {i | p i}) := MeasurableEquiv.setOfPred.measurable
  rw [← hJoint, Measure.map_map hSetMeas
    (measurable_pi_iff.mpr (fun i : Fin N => measurable_occupied a width i.val))]
  rfl

def occupiedCount (N : ℕ) (a width : ℝ) (events : Measure ℝ) : ℕ := (occupiedSet N a width events).ncard

theorem measurable_occupiedCount (N : ℕ) (a width : ℝ) : Measurable (occupiedCount N a width) :=
  measurable_ncard.comp (measurable_occupiedSet N a width)

/-- Exact binomial mass function for the number of occupied equal-width
bins of the actual stationary exponential source. -/
theorem occupiedCount_mass {rate : ℝ≥0} (hr : 0 < rate) (N k : ℕ) (a width : ℝ) (hWidth : 0 ≤ width) :
    (EquilibriumExponential.sourceLaw rate) {events | occupiedCount N a width events = k} =
      ENNReal.ofReal ((N.choose k : ℝ) * (parameter rate width hWidth : ℝ) ^ k *
        (1 - (parameter rate width hWidth : ℝ)) ^ (N - k)) := by
  have hp := occupiedSet_law hr N a width hWidth
  have hNcard : (EquilibriumExponential.sourceLaw rate).map (occupiedCount N a width) =
      (setBernoulli (Set.univ : Set (Fin N)) (parameter rate width hWidth)).map Set.ncard := by
    rw [← hp.map_eq, Measure.map_map measurable_ncard (measurable_occupiedSet N a width)]
    rfl
  have h := congrArg (fun law : Measure ℕ => law {k}) hNcard
  rw [Measure.map_apply (measurable_occupiedCount N a width) (measurableSet_singleton k),
    map_ncard_setBernoulli_singleton (Set.finite_univ)] at h
  simpa only [Set.preimage, Set.mem_singleton_iff, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using h

theorem bin_probability_limit (r : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-r / (n : ℝ)))) atTop (𝓝 r) := by
  have hDerivative : HasDerivAt (fun x : ℝ => 1 - Real.exp (-r * x)) r 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-r * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (-r))) using 1 <;> simp [Function.comp_def]
    funext x
    rfl
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have h := hDerivative.tendsto_slope_zero.comp hInv
  simpa only [Function.comp_def, zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero,
    inv_inv, smul_eq_mul, div_eq_mul_inv] using h

/-- The exact occupied-bin probabilities converge to the Poisson masses.
The remaining pathwise step identifies sufficiently fine occupied-bin
counts with the actual number of source points in the interval. -/
theorem occupiedCount_mass_tendsto {rate : ℝ≥0} (hr : 0 < rate) (T : ℝ≥0) (a : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (EquilibriumExponential.sourceLaw rate)
      {events | occupiedCount n a ((T : ℝ) / n) events = k}) atTop
      (𝓝 (poissonMeasure (rate * T) {k})) := by
  have hProbability : Tendsto (fun n : ℕ => (n : ℝ) * (parameter rate ((T : ℝ) / n) (by positivity) : ℝ))
      atTop (𝓝 ((rate : ℝ) * T)) := by
    convert bin_probability_limit ((rate : ℝ) * T) using 1
    funext n
    congr 2
    change 1 - Real.exp (-(rate : ℝ) * ((T : ℝ) / n)) = 1 - Real.exp (-((rate : ℝ) * T) / n)
    congr 2
    ring
  have h := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_choose_mul_pow_of_tendsto_mul_atTop k hProbability)
  have hMass (n : ℕ) := occupiedCount_mass hr n k a ((T : ℝ) / n)
    (div_nonneg (NNReal.coe_nonneg T) (Nat.cast_nonneg n))
  simp_rw [hMass]
  rw [poissonMeasure_singleton]
  simpa only [NNReal.coe_mul, Function.comp_def] using h
end ButterflyQueues.SourceOccupiedBins
