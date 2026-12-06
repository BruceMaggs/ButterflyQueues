module
public import ButterflyQueues.PSBusyInputSkeleton
public import ButterflyQueues.PSCycles
public import ButterflyQueues.CycleLawTransport
public import ButterflyQueues.LCFSStationaryIdentification
public import ButterflyQueues.SourcePoissonProcess
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSCycleInput
open PSBusyTrace

def diagonalPoint (p : Point) : Point := (p.1, p.1)
def diagonal (v : Trace) : Trace := (v.1, v.2.map diagonalPoint)
def liftInput (v : ℕ × Measure ℝ) : Trace := (v.1, v.2.map (fun a => (a, a)))

theorem measurable_diagonalPoint : Measurable diagonalPoint := measurable_fst.prodMk measurable_fst

theorem measurable_diagonal : Measurable diagonal :=
  measurable_fst.prodMk ((Measure.measurable_map _ measurable_diagonalPoint).comp measurable_snd)

theorem measurable_liftInput : Measurable liftInput :=
  measurable_fst.prodMk ((Measure.measurable_map _ (measurable_id.prodMk measurable_id)).comp measurable_snd)

theorem diagonal_input : diagonal = liftInput ∘ PSBusyInputSkeleton.input := by
  funext v
  apply Prod.ext
  · rfl
  · change v.2.map diagonalPoint = (v.2.map Prod.fst).map (fun a : ℝ => (a, a))
    rw [Measure.map_map (show Measurable (fun a : ℝ => (a, a)) from by fun_prop) measurable_fst]
    rfl

theorem diagonal_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (law rate).map diagonal = (LCFSTraceCovariance.concreteLaw (rate : ℝ)).map diagonal := by
  rw [diagonal_input, ← Measure.map_map measurable_liftInput PSBusyInputSkeleton.measurable_input,
    PSBusyInputSkeleton.input_law hr hRate,
    Measure.map_map measurable_liftInput PSBusyInputSkeleton.measurable_input]

def forget (data : PSCycles.Base) : PSCycles.Base := ((fun i => diagonal (data.1 i)), data.2)

theorem measurable_forget : Measurable forget :=
  (measurable_pi_iff.mpr (fun i => measurable_diagonal.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd

theorem forget_base_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (PSCycles.baseLaw rate).map forget = (LCFSConcreteCycles.baseLaw rate).map forget := by
  letI := PSBusyTrace.law_probability hr hRate
  letI := LCFSTraceCovariance.concreteLaw_probability hr
  letI := EquilibriumExponential.gapProcess_probability hr
  have hf : Measurable (fun a : ℤ → Trace => fun i => diagonal (a i)) :=
    measurable_pi_iff.mpr (fun i => measurable_diagonal.comp (measurable_pi_apply i))
  change (((Measure.infinitePi (fun _ : ℤ => law rate)).prod _).map
    (Prod.map (fun a : ℤ → Trace => fun i => diagonal (a i)) id)) =
    (((Measure.infinitePi (fun _ : ℤ => LCFSTraceCovariance.concreteLaw (rate : ℝ))).prod _).map
    (Prod.map (fun a : ℤ → Trace => fun i => diagonal (a i)) id))
  rw [← Measure.map_prod_map _ _ hf measurable_id, ← Measure.map_prod_map _ _ hf measurable_id]
  simp only [Measure.map_id]
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_diagonal),
    Measure.infinitePi_map_pi _ (fun _ => measurable_diagonal)]
  simp_rw [diagonal_law hr hRate]

theorem forget_roof (data : PSCycles.Base) : LCFSConcreteCycles.roof (forget data) = LCFSConcreteCycles.roof data := rfl

theorem forget_busyStart (data : PSCycles.Base) (i : ℤ) :
    LCFSConcreteCycles.busyStart (forget data) i = LCFSConcreteCycles.busyStart data i := by rfl

theorem cut_map (μ : Measure Point) (f : Point → Point) (hf : Measurable f) :
    LCFSTraceTransform.cut (μ.map f) = (LCFSTraceTransform.cut μ).map f := by
  unfold LCFSTraceTransform.cut
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  split_ifs <;> simp

theorem shifted_arrivals_diagonal (μ : Measure Point) (offset : ℝ) :
    (LCFSTraceTransform.shift (offset, μ.map diagonalPoint)).map Prod.fst =
      (LCFSTraceTransform.shift (offset, μ)).map Prod.fst := by
  rw [LCFSConcreteCycles.shift_eq_cut, LCFSConcreteCycles.shift_eq_cut]
  have hs : Measurable (fun p : Point => (p.1 + offset, p.2 + offset)) := by fun_prop
  rw [Measure.map_map measurable_fst hs, Measure.map_map measurable_fst hs,
    cut_map μ diagonalPoint measurable_diagonalPoint]
  change ((LCFSTraceTransform.cut μ).map diagonalPoint).map (fun p => p.1 + offset) = _
  rw [Measure.map_map (measurable_fst.add_const offset) measurable_diagonalPoint]
  rfl

def arrivalObserve (pair : PSCycles.Base × ℝ) : Measure ℝ :=
  (LCFSConcreteCycles.observe pair).map Prod.fst

theorem measurable_arrivalObserve : Measurable arrivalObserve :=
  (Measure.measurable_map Prod.fst measurable_fst).comp LCFSConcreteCycles.measurable_observe

theorem arrivalObserve_forget (data : PSCycles.Base) (t : ℝ) :
    arrivalObserve (forget data, t) = arrivalObserve (data, t) := by
  unfold arrivalObserve LCFSConcreteCycles.observe
  rw [Measure.map_sum measurable_fst.aemeasurable, Measure.map_sum measurable_fst.aemeasurable]
  apply congrArg Measure.sum
  funext i
  unfold LCFSConcreteCycles.cycleMeasure
  rw [forget_busyStart]
  exact shifted_arrivals_diagonal (data.1 i).2 _

theorem frequency_eq {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PSCycles.frequency rate = LCFSConcreteCycles.frequency rate := by
  apply NNReal.coe_injective
  rw [PSCycles.frequency_coe hr hRate, LCFSConcreteCycles.frequency_coe hr hRate]

theorem sample_forget_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (PSCycles.sampleLaw rate).map (CycleLawTransport.changeBase forget) =
      (LCFSConcreteCycles.sampleLaw rate).map (CycleLawTransport.changeBase forget) := by
  letI := PSCycles.baseLaw_probability hr hRate
  letI := LCFSConcreteCycles.baseLaw_probability hr
  let ν := (PSCycles.baseLaw rate).map forget
  have hn : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hfPS : MeasurePreserving forget (PSCycles.baseLaw rate) ν := ⟨measurable_forget, rfl⟩
  have hfOld : MeasurePreserving forget (LCFSConcreteCycles.baseLaw rate) ν :=
    ⟨measurable_forget, (forget_base_law hr hRate).symm⟩
  have hPS := CycleLawTransport.law_preserving _ _ forget hfPS
    LCFSConcreteCycles.roof LCFSConcreteCycles.roof LCFSConcreteCycles.measurable_roof
    forget_roof (PSCycles.frequency rate)
  have hOld := CycleLawTransport.law_preserving _ _ forget hfOld
    LCFSConcreteCycles.roof LCFSConcreteCycles.roof LCFSConcreteCycles.measurable_roof
    forget_roof (PSCycles.frequency rate)
  have hRoof : PSCycles.roof = LCFSConcreteCycles.roof := rfl
  calc
    _ = CycleReversal.law ν LCFSConcreteCycles.roof (PSCycles.frequency rate) := by
      simpa only [PSCycles.sampleLaw, hRoof] using hPS.map_eq
    _ = _ := by
      simpa only [frequency_eq hr hRate, LCFSConcreteCycles.sampleLaw] using hOld.map_eq.symm

theorem sample_arrival_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (PSCycles.sampleLaw rate).map arrivalObserve = (LCFSConcreteCycles.sampleLaw rate).map arrivalObserve := by
  have he := congrArg (fun μ : Measure (PSCycles.Base × ℝ) => μ.map arrivalObserve) (sample_forget_law hr hRate)
  have hm : Measurable (CycleLawTransport.changeBase forget) :=
    (measurable_forget.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_arrivalObserve hm, Measure.map_map measurable_arrivalObserve hm] at he
  have hc : arrivalObserve ∘ CycleLawTransport.changeBase forget = arrivalObserve :=
    funext (fun p => arrivalObserve_forget p.1 p.2)
  rwa [hc] at he

/-- The complete stationary PS arrival process has the original Poisson
source law, proved by matching busy-block inputs and their duration jointly. -/
theorem arrivals_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving LCFSCycles.arrivalProcess (PSCycles.pathLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨LCFSCycles.measurable_arrivalProcess, ?_⟩
  have hPS : PSCycles.observe = LCFSConcreteCycles.observe := rfl
  have he := sample_arrival_law hr hRate
  change (PSCycles.sampleLaw rate).map (LCFSCycles.arrivalProcess ∘ PSCycles.observe) =
      (LCFSConcreteCycles.sampleLaw rate).map (LCFSCycles.arrivalProcess ∘ LCFSConcreteCycles.observe) at he
  rw [PSCycles.pathLaw, Measure.map_map LCFSCycles.measurable_arrivalProcess PSCycles.measurable_observe, he,
    ← Measure.map_map LCFSCycles.measurable_arrivalProcess LCFSConcreteCycles.measurable_observe]
  change (LCFSConcreteCycles.pathLaw rate).map LCFSCycles.arrivalProcess = _
  rw [← LCFSStationaryIdentification.stationary_law_eq hr hRate]
  exact LCFSSourcePaths.law_arrival_marginal hr

theorem poisson_arrivals {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson LCFSCycles.arrivalProcess rate (PSCycles.pathLaw rate) :=
  (SourcePoissonProcess.isPoisson rate).precomp LCFSCycles.arrivalProcess (arrivals_law hr hRate)

/-- Poisson output for the complete stationary PS cycle path law, with
all independent-count assertions inherited from the original source. -/
theorem poisson_departures {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson LCFSCycles.departureProcess rate (PSCycles.pathLaw rate) :=
  PoissonDeparture.poisson_departures_of_time_reversal (poisson_arrivals hr hRate)
    LCFSCycles.measurable_departureProcess LCFSCycles.reversePath
    (PSCycles.pathLaw_reverse_preserving hr hRate) (Eventually.of_forall LCFSCycles.reverse_swaps)
end ButterflyQueues.PSCycleInput