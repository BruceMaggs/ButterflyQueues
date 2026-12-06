module
public import ButterflyQueues.BypassWiredPoissonFifoLimits
public import ButterflyQueues.ClippedPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassWiredPhysicalObservations
open Butterfly TailCoupling BypassWiredPoissonFifoLimits
variable {d : ℕ}

def population (n : ℕ) (hn : n ≤ d) (state : Cube d) : ENNReal :=
  ∑ s : Fin n, ∑ v : Address d,
    FifoPopulationAccounting.countOfWork (state ⟨s.val, by omega⟩ v true)

theorem measurable_population (n : ℕ) (hn : n ≤ d) : Measurable (population n hn) := by
  exact Finset.measurable_sum _ (fun s _ => Finset.measurable_sum _ (fun v _ =>
    FifoPopulationAccounting.measurable_countOfWork.comp
      ((measurable_pi_apply true).comp ((measurable_pi_apply v).comp
        (measurable_pi_apply (⟨s.val, by omega⟩ : Fin d))))))

theorem physical_prefix (wire : Fin d → Fin d) (external : Inputs d) (marks : Fin d → TailCoupling.Marks d)
    (hExternal : BypassLayerAccounting.Regular external)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ d) :
    BypassWiredPrefixAccounting.prefixPopulation wire external marks t n hn =
      population n hn (BypassWiredOrdinaryHistory.ordinary wire (external, marks) t) := by
  have hQueue (s : Fin d) (v : Address d) :
      FifoPopulationAccounting.population (BypassLayerAccounting.routed
        (BypassWiredPrefixAccounting.arrivals wire external marks s.val s.isLt.le) (marks s) v true) t =
      FifoPopulationAccounting.countOfWork
        (BypassWiredOrdinaryHistory.ordinary wire (external, marks) t s v true) := by
    have hReg := BypassWiredPrefixAccounting.arrivals_regular wire external marks hExternal hInfinite s.val s.isLt.le
    exact FifoPopulationAccounting.population_eq_ceil
      (BypassLayerAccounting.routed_monotone _ _ hReg (hInfinite s) v true)
      (BypassLayerAccounting.routed_future _ _ hReg (hInfinite s) v true) t ht
  induction n with
  | zero => simp [BypassWiredPrefixAccounting.prefixPopulation, population]
  | succ n ih =>
    rw [BypassWiredPrefixAccounting.prefixPopulation, ih (by omega)]
    change _ = ∑ s : Fin (n + 1), _
    rw [Fin.sum_univ_castSucc]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => hQueue ⟨n, by omega⟩ v)

theorem ordinary_good {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᵐ pair ∂(Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate)).prod
      (RatedButterfly.routingLaw d p),
      BypassLayerAccounting.Regular pair.1 ∧
        ∀ s v port, {n : ℕ | pair.2 s v (n : ℤ) = port}.Infinite := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have : IsProbabilityMeasure (LCFSBoundaryRouting.futureLaw rate) := by
    unfold LCFSBoundaryRouting.futureLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr PoissonFutureStream.measurable_stream).aemeasurable).2 inferInstance
  have hExt : ∀ᵐ ext ∂Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate),
      BypassLayerAccounting.Regular ext := by
    change ∀ᵐ ext ∂Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate),
      ∀ v, Monotone (ext v) ∧ Tendsto (ext v) atTop atTop
    rw [ae_all_iff]
    intro v
    have hs : MeasurePreserving PoissonFutureStream.stream (EquilibriumExponential.sourceLaw rate)
        (LCFSBoundaryRouting.futureLaw rate) :=
      ⟨measurable_pi_iff.mpr PoissonFutureStream.measurable_stream, rfl⟩
    have he : ∀ᵐ stream ∂LCFSBoundaryRouting.futureLaw rate,
        Monotone stream ∧ Tendsto stream atTop atTop := by
      have hm : MeasurableSet {stream : ℕ → ℝ | Monotone stream ∧ Tendsto stream atTop atTop} := by
        have hMono : MeasurableSet {stream : ℕ → ℝ | Monotone stream} := by
          have he : {stream : ℕ → ℝ | Monotone stream} =
              ⋂ i : ℕ, ⋂ j : ℕ, {stream : ℕ → ℝ | i ≤ j → stream i ≤ stream j} := by
            ext stream
            simp [Monotone]
          rw [he]
          exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => by
            by_cases hij : i ≤ j
            · simp only [hij, true_implies]
              exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
            · simp only [hij, false_implies, Set.setOf_true]
              exact MeasurableSet.univ))
        exact hMono.inter (measurableSet_tendsto atTop (fun n => measurable_pi_apply n))
      rw [← hs.map_eq, ae_map_iff hs.measurable.aemeasurable hm]
      filter_upwards [PoissonFutureStream.ae_future hr] with μ hμ
      exact ⟨PoissonFutureStream.monotone μ, hμ⟩
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate) v).quasiMeasurePreserving.ae he
  have hMarks : ∀ᵐ marks ∂RatedButterfly.routingLaw d p,
      ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite := by
    rw [ae_all_iff]
    intro s
    have hh := (measurePreserving_eval_infinitePi
      (fun _ : Fin d => QueueInput.routingInputLaw (Address d) p) s).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address d) p)
    filter_upwards [hh] with marks hm
    intro v port
    exact routing_infinite_of_density _ _
      (FirstLevelDepartureStreams.port_positive p hp hp' port) ((hm v).2.1 port)
  exact ((Measure.quasiMeasurePreserving_fst (ν := RatedButterfly.routingLaw d p)).ae hExt).and
    ((measurePreserving_snd (μ := Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate))).quasiMeasurePreserving.ae hMarks)

/-- Physical finite-start populations, including the job in service,
have the stationary bounded-observation limit. No moment convergence
or finite stationary mean is assumed. -/
theorem ordinary_limit (k : ℕ) (wire : Fin (k + 1) → Fin (k + 1)) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) (hn : n ≤ k + 1) (cap : NNReal) :
    Tendsto (fun j : ℕ => ∫ pair,
      ClippedPopulation.clip cap (BypassWiredPrefixAccounting.prefixPopulation wire pair.1 pair.2 (j : ℝ) n hn)
      ∂(Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) atTop
      (𝓝 (∫ sample, ClippedPopulation.clip cap (population n hn
        (view ((BypassWiredNativeFifoHistory.model wire (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
        ∂(BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  have h := BypassWiredPoissonFifoLimits.observation_limit k wire hr hp hp' hLoad
    (ClippedPopulation.clip cap ∘ population n hn)
    ((ClippedPopulation.measurable_clip cap).comp (measurable_population n hn)) cap
    (fun _ => ClippedPopulation.clip_bound cap _)
  apply h.congr'
  apply Eventually.of_forall
  intro j
  apply integral_congr_ae
  filter_upwards [ordinary_good (d := k + 1) hr p hp hp'] with pair hg
  exact congrArg (ClippedPopulation.clip cap)
    (physical_prefix wire pair.1 pair.2 hg.1 hg.2 (j : ℝ) (Nat.cast_nonneg j) n hn).symm

end ButterflyQueues.BypassWiredPhysicalObservations
