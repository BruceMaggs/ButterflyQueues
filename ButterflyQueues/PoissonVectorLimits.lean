module
public import ButterflyQueues.EventuallyEqualLaws

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section

namespace ButterflyQueues.PoissonVectorLimits

def natLaw {k : ℕ} (r : Fin k → ℝ≥0) : Measure (Fin k → ℕ) :=
  Measure.infinitePi (fun i => poissonMeasure (r i))
def countLaw {k : ℕ} (r : Fin k → ℝ≥0) : Measure (Fin k → ℝ≥0∞) :=
  Measure.infinitePi (fun i => (poissonMeasure (r i)).map (fun n : ℕ => (n : ℝ≥0∞)))
def cast {k : ℕ} (v : Fin k → ℕ) (i : Fin k) : ℝ≥0∞ := v i
def round {k : ℕ} (v : Fin k → ℝ≥0∞) (i : Fin k) : ℕ := Nat.floor (v i).toReal

theorem measurable_cast (k : ℕ) : Measurable (cast (k := k)) :=
  measurable_pi_iff.mpr (fun i => (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_pi_apply i))
theorem measurable_round (k : ℕ) : Measurable (round (k := k)) :=
  measurable_pi_iff.mpr (fun i => Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (measurable_pi_apply i)))

theorem round_cast {k : ℕ} (v : Fin k → ℕ) : round (cast v) = v := by
  funext i
  simp [round, cast, ENNReal.toReal_natCast, Nat.floor_natCast]

theorem cast_map {k : ℕ} (r : Fin k → ℝ≥0) : (natLaw r).map cast = countLaw r :=
  Measure.infinitePi_map_pi (fun i => poissonMeasure (r i)) (fun _ => measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)))

theorem round_map {k : ℕ} (r : Fin k → ℝ≥0) : (countLaw r).map round = natLaw r := by
  rw [← cast_map r, Measure.map_map (measurable_round k) (measurable_cast k)]
  have hId : round ∘ cast = (id : (Fin k → ℕ) → (Fin k → ℕ)) := funext round_cast
  rw [hId, Measure.map_id]

theorem ae_cast_round {k : ℕ} (r : Fin k → ℝ≥0) :
    ∀ᵐ v ∂countLaw r, cast (round v) = v := by
  rw [← cast_map r]
  apply (ae_map_iff (measurable_cast k).aemeasurable
    (measurableSet_eq_fun ((measurable_cast k).comp (measurable_round k)) measurable_id)).mpr
  apply Eventually.of_forall
  intro v
  change cast (round (cast v)) = cast v
  rw [round_cast]

theorem singleton_tendsto {k : ℕ} {r : ℕ → Fin k → ℝ≥0} {r₀ : Fin k → ℝ≥0}
    (hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 (r₀ i))) (v : Fin k → ℕ) :
    Tendsto (fun n => natLaw (r n) {v}) atTop (𝓝 (natLaw r₀ {v})) := by
  simp only [natLaw, Measure.infinitePi_singleton_of_fintype]
  apply ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
  · intro i _
    have hContinuous : Continuous (fun x : ℝ≥0 => poissonMeasure x {v i}) := by
      simp_rw [poissonMeasure_singleton]
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    exact (hContinuous.tendsto _).comp (hr i)
  · intro i _
    exact measure_ne_top _ _


/-- Full finite-dimensional Poisson laws pass through almost-sure
eventual equality when all rate parameters converge. -/
theorem of_ae_eventually_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (X : ℕ → Ω → (Fin k → ℝ≥0∞)) (Y : Ω → (Fin k → ℝ≥0∞))
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (r : ℕ → Fin k → ℝ≥0) (r₀ : Fin k → ℝ≥0)
    (hLaw : ∀ n, HasLaw (X n) (countLaw (r n)) P)
    (hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 (r₀ i)))
    (hEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y ω) :
    HasLaw Y (countLaw r₀) P := by
  let U (n : ℕ) (ω : Ω) := round (X n ω)
  let V (ω : Ω) := round (Y ω)
  have hU (n : ℕ) : Measurable (U n) := (measurable_round k).comp (hX n)
  have hV : Measurable V := (measurable_round k).comp hY
  have hULaw (n : ℕ) : HasLaw (U n) (natLaw (r n)) P :=
    (show HasLaw round (natLaw (r n)) (countLaw (r n)) from
      ⟨(measurable_round k).aemeasurable, round_map (r n)⟩).comp (hLaw n)
  have hEqNat : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, U n ω = V ω := by
    filter_upwards [hEq] with ω hp
    filter_upwards [hp] with n hn
    exact congrArg round hn
  have hVL : HasLaw V (natLaw r₀) P := by
    refine ⟨hV.aemeasurable, Measure.ext_of_singleton (fun v => ?_)⟩
    rw [Measure.map_apply hV (measurableSet_singleton v)]
    have hProb := EventuallyEqualLaws.probability_tendsto P hU hV hEqNat (measurableSet_singleton v)
    have hMass (n : ℕ) : P ((U n) ⁻¹' {v}) = natLaw (r n) {v} := by
      rw [← (hULaw n).map_eq, Measure.map_apply (hU n) (measurableSet_singleton v)]
    simp_rw [hMass] at hProb
    exact tendsto_nhds_unique hProb (singleton_tendsto hr v)
  have hEach (n : ℕ) : ∀ᵐ ω ∂P, cast (round (X n ω)) = X n ω := by
    have h := ae_cast_round (r n)
    rw [← (hLaw n).map_eq] at h
    exact (ae_map_iff (hX n).aemeasurable
      (measurableSet_eq_fun ((measurable_cast k).comp (measurable_round k)) measurable_id)).mp h
  have hCast : ∀ᵐ ω ∂P, cast (V ω) = Y ω := by
    filter_upwards [ae_all_iff.mpr hEach, hEq] with ω hp he
    obtain ⟨n, hn⟩ := he.exists
    change cast (round (Y ω)) = Y ω
    rw [← hn]
    exact hp n
  apply ((show HasLaw cast (countLaw r₀) (natLaw r₀) from
    ⟨(measurable_cast k).aemeasurable, cast_map r₀⟩).comp hVL).congr
  filter_upwards [hCast] with ω hp
  exact hp.symm
end ButterflyQueues.PoissonVectorLimits
