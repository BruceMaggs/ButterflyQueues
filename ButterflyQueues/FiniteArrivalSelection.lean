module
public import ButterflyQueues.RandomMarkedCount
public import ButterflyQueues.LCFSOnPoissonSource
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.FiniteArrivalSelection
variable {Ω : Type*} [MeasurableSpace Ω]

def select (predicate : Ω → ℤ → Prop) (ω : Ω) : Finset ℤ := by
  classical
  exact if h : Set.Finite {i | predicate ω i} then h.toFinset else ∅

theorem measurableSet_finite (predicate : Ω → ℤ → Prop)
    (hPredicate : ∀ i, MeasurableSet {ω | predicate ω i}) :
    MeasurableSet {ω | Set.Finite {i | predicate ω i}} := by
  classical
  have hEq : {ω | Set.Finite {i | predicate ω i}} =
      ⋃ S : Finset ℤ, ⋂ i : ℤ, {ω | predicate ω i → i ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨h.toFinset, fun i hi => h.mem_toFinset.mpr hi⟩
    · rintro ⟨S, hS⟩
      exact S.finite_toSet.subset hS
  rw [hEq]
  apply MeasurableSet.iUnion
  intro S
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ S
  · simpa only [hi, implies_true, Set.ofPred_true] using MeasurableSet.univ
  · have hc := (hPredicate i).compl
    convert hc using 1
    ext ω
    simp only [Set.mem_ofPred_eq, hi, imp_false, Set.mem_compl_iff]

theorem mem_select_iff (predicate : Ω → ℤ → Prop) (ω : Ω) (i : ℤ) :
    i ∈ select predicate ω ↔ Set.Finite {j | predicate ω j} ∧ predicate ω i := by
  classical
  unfold select
  split_ifs with h
  · simp only [h.mem_toFinset, h, true_and, Set.mem_ofPred_eq]
  · simp [h]

theorem measurable_select (predicate : Ω → ℤ → Prop)
    (hPredicate : ∀ i, MeasurableSet {ω | predicate ω i}) : Measurable (select predicate) := by
  rw [measurable_finset_iff]
  intro i
  apply measurableSet_setOfPred.mp
  simp_rw [mem_select_iff]
  exact (measurableSet_finite predicate hPredicate).inter (hPredicate i)

open BilateralRenewal

def window (region : Set ℝ) (pair : Gaps × ℝ) : Finset ℤ :=
  select (fun pair i => anchor pair.1 i - pair.2 ∈ region) pair

theorem measurable_window (region : Set ℝ) (hRegion : MeasurableSet region) :
    Measurable (window region) :=
  measurable_select _ (fun i => hRegion.preimage
    (((measurable_anchor i).comp measurable_fst).sub measurable_snd))

theorem window_finite (gaps : Gaps)
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot)
    (phase lo hi : ℝ) :
    Set.Finite {i | anchor gaps i - phase ∈ Set.Ioc lo hi} :=
  (bounded_indices_finite gaps hFuture hPast phase lo hi).subset (fun _ h => ⟨h.1.le, h.2⟩)

/-- Actual finite-window population of source arrival identities agrees
exactly with the original arrival point-measure count. -/
theorem window_card (region : Set ℝ) (hRegion : MeasurableSet region) (pair : Gaps × ℝ)
    (hFinite : Set.Finite {i | anchor pair.1 i - pair.2 ∈ region}) :
    state pair region = ((window region pair).card : ℝ≥0∞) := by
  classical
  rw [state, Measure.sum_apply _ hRegion]
  rw [tsum_eq_sum (s := window region pair) (fun i hi => ?_)]
  · calc
      _ = ∑ _i ∈ window region pair, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hm := ((mem_select_iff _ pair i).mp hi).2
        simp [Measure.dirac_apply', hRegion, hm]
      _ = _ := by simp
  · have hm : anchor pair.1 i - pair.2 ∉ region := by
      intro hm
      apply hi
      exact (mem_select_iff _ pair i).mpr ⟨hFinite, hm⟩
    simp [Measure.dirac_apply', hRegion, hm]

theorem ae_window_finite {rate : ℝ≥0} (hr : 0 < rate) (lo hi : ℝ) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      Set.Finite {i | anchor pair.1 i - pair.2 ∈ Set.Ioc lo hi} := by
  have hp := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.clock_ae_regular hr)
  have hs := Measure.ae_smul_measure (ae_restrict_of_ae hp
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  filter_upwards [hs] with pair hg
  exact window_finite pair.1 hg.2.1 hg.2.2 pair.2 lo hi

theorem window_count_law {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    HasLaw (fun pair => (window (Set.Ioc a (a + T)) pair).card)
      (poissonMeasure (rate * T)) (PoissonOriginCalibration.samplingLaw rate) := by
  have hPres : MeasurePreserving state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  apply ((SourceIntervalPoisson.count_law hr a T).comp hPres.hasLaw).congr
  filter_upwards [ae_window_finite hr a (a + T)] with pair hp
  dsimp only [Function.comp_apply]
  rw [SourceIntervalPoisson.count, window_card _ measurableSet_Ioc pair hp,
    ENNReal.toReal_natCast, Nat.floor_natCast]
end ButterflyQueues.FiniteArrivalSelection
