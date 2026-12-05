module
public import ButterflyQueues.NativePacketOutputs
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativeRateCalibration
open Butterfly StationaryPacketHistory
variable {rate : NNReal} {p : unitInterval}

theorem port_rates_sum (rate : NNReal) (p : unitInterval) :
    (RoutedPoissonSourceLaw.portRate rate p false : ENNReal) +
      (RoutedPoissonSourceLaw.portRate rate p true : ENNReal) = (rate : ENNReal) := by
  rw [← ENNReal.coe_add]
  apply congrArg (fun x : NNReal => (x : ENNReal))
  apply NNReal.eq
  simp only [NNReal.coe_add, RoutedPoissonSourceLaw.portRate, PoissonColourCounts.routing_rate,
    QueueInput.portProbability, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem probability_mul_rate (rate : NNReal) (p : unitInterval) (port : Bool) :
    ENNReal.ofReal (QueueInput.portProbability p port) * (rate : ENNReal) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) := by
  have hQ : 0 ≤ QueueInput.portProbability p port := by
    cases port <;> simp only [QueueInput.portProbability, Bool.false_eq_true, ite_false, ite_true]
    · exact sub_nonneg.mpr p.property.2
    · exact p.property.1
  have hRate : ENNReal.ofReal (rate : ℝ) = (rate : ENNReal) := ENNReal.ofReal_coe_nnreal
  rw [← hRate, ← ENNReal.ofReal_mul hQ, mul_comm]
  rw [← PoissonColourCounts.routing_rate rate p port]
  exact ENNReal.ofReal_coe_nnreal

variable (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

def ArrivalsMean (n : ℕ) (hn : n < k + 1) : Prop := ∀ (v : Address (k + 1)) (port : Bool)
    (s : Set ℝ), MeasurableSet s →
    (∫⁻ sample, ((native hr hp hp' hLoad n hn).events sample n (v, port)).map Prod.fst s
      ∂(NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume s

def OutputsMean (n : ℕ) (hn : n < k + 1) : Prop := ∀ (v : Address (k + 1)) (port : Bool)
    (s : Set ℝ), MeasurableSet s →
    (∫⁻ sample, TwoSidedMerge.countingMeasure
      ((NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.input.output sample v port) s
      ∂(NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume s

theorem outputs_of_arrivals (n : ℕ) (hn : n < k + 1) (hArrival : ArrivalsMean k hr hp hp' hLoad n hn) :
    OutputsMean k hr hp hp' hLoad n hn := by
  intro v port s hs
  calc
    _ = ∫⁻ sample, ((native hr hp hp' hLoad n hn).events sample n (v, port)).map MarkedCampbell.departureEpoch s
        ∂(NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure := by
      apply lintegral_congr_ae
      filter_upwards [NativePacketOutputs.native_last_output_identity hr hp hp' hLoad n hn s hs] with sample hSample
      exact hSample v port
    _ = ∫⁻ sample, ((native hr hp hp' hLoad n hn).events sample n (v, port)).map Prod.fst s
        ∂(NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure :=
      PacketFlowBalance.expected_departures_eq_arrivals (NativePacketMarginals.process k hr hp hp' hLoad n hn (Fin.last n) v port) s hs
    _ = _ := hArrival v port s hs

theorem first_arrivals : ArrivalsMean k hr hp hp' hLoad 0 (by omega) := by
  intro v port s hs
  have hEval : MeasurePreserving (fun sample : RetainedInitialLayer.Sample (k + 1) => sample.val.1 v)
      (RetainedInitialLayer.law (k + 1) rate p) (StationaryFirstLevel.law rate p) := by
    have := StationaryFirstLevel.law_probability hr p
    exact (measurePreserving_eval_infinitePi (fun _ : Address (k + 1) => StationaryFirstLevel.law rate p) v).comp
      (RetainedInitialLayer.configuration_preserving (k + 1) hr p hp hp' hLoad)
  calc
    _ = ∫⁻ cfg : StationaryFirstLevel.Snapshot, (cfg port).map Prod.fst s ∂StationaryFirstLevel.law rate p :=
      hEval.lintegral_comp (((Measure.measurable_coe hs).comp (Measure.measurable_map _ measurable_fst)).comp
        (measurable_pi_apply port))
    _ = _ := PacketFlowBalance.first_arrival_mean hr hp hp' port s hs

theorem next_arrivals (n : ℕ) (hn : n + 1 < k + 1) (hOutput : OutputsMean k hr hp hp' hLoad n (by omega)) :
    ArrivalsMean k hr hp hp' hLoad (n + 1) hn := by
  intro v port s hs
  let old := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin (k + 1) := ⟨n, by omega⟩
  have hFull := StationaryButterflyStep.ae_good old.base.input stage hr p hp hp' hLoad old.base.rates
  have hMerged : (∫⁻ sample, TwoSidedMerge.countingMeasure
      (StationaryButterflyStep.merged old.base.input stage sample v) s ∂old.base.measure) =
      (rate : ENNReal) * volume s := by
    have hMeas (w : Address (k + 1)) (b : Bool) : Measurable
        (fun sample => TwoSidedMerge.countingMeasure (old.base.input.output sample w b) s) :=
      (Measure.measurable_coe hs).comp
        (CanonicalDeparture.measurable_points _ (old.base.input.measurable_time w b))
    simp_rw [StationaryButterflyStep.merged_countingMeasure, add_apply]
    rw [lintegral_add_left (hMeas v false), hOutput v false s hs,
      hOutput (flipBit stage v) true s hs, ← add_mul, port_rates_sum]
  have hNext := PacketFlowBalance.good_downstream_arrival_mean old.base.input stage p hFull v port s hs
  rw [hMerged, ← mul_assoc, probability_mul_rate] at hNext
  calc
    _ = ∫⁻ pair : StationaryButterflyStep.GoodSample old.base.input stage,
        (StationaryButterflyStep.snapshot old.base.input stage pair.val v port).map Prod.fst s
        ∂StationaryButterflyStep.goodLaw old.base.input stage p := by
      apply lintegral_congr
      intro sample
      change (if n + 1 = old.length then StationaryButterflyStep.snapshot old.base.input stage sample.val v port
        else (native hr hp hp' hLoad n (by omega)).events
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) (n + 1) (v, port)).map Prod.fst s = _
      have hLength : old.length = n + 1 := NativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)
      rw [ite_eq_left hLength.symm]
    _ = _ := hNext

/-- Concrete first-moment arrival and departure rates at every native
FIFO prefix, obtained from original Poisson inputs, physical flow balance,
and fresh routing. Downstream arrivals are not asserted to be Poisson. -/
theorem prefix_means (n : ℕ) (hn : n < k + 1) :
    ArrivalsMean k hr hp hp' hLoad n hn ∧ OutputsMean k hr hp hp' hLoad n hn := by
  induction n with
  | zero =>
      have hA := first_arrivals k hr hp hp' hLoad
      exact ⟨hA, outputs_of_arrivals k hr hp hp' hLoad 0 hn hA⟩
  | succ n ih =>
      have hA := next_arrivals k hr hp hp' hLoad n hn (ih (by omega)).2
      exact ⟨hA, outputs_of_arrivals k hr hp hp' hLoad (n + 1) hn hA⟩
/-- The actual Palm arrival intensity of every retained native FIFO queue
is the original prescribed Poisson source rate times its routing probability. -/
theorem native_rate (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) :
    (MeasureCampbell.native k hr hp hp' hLoad j v port).rate =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) := by
  let prefixProcess := NativePacketMarginals.process k hr hp hp' hLoad j.val j.isLt (Fin.last j.val) v port
  have hPrefix := NativePacketMarginals.prefix_intensity (d := k + 1) hr hp hp' hLoad
    j.val k j.isLt (by omega) (by omega) j.val (by omega) (v, port)
  have hRate : (MeasureCampbell.native k hr hp hp' hLoad j v port).rate = prefixProcess.rate :=
    congrArg (fun M : Measure LittleLaw.PacketMark => MarkedCampbell.unitMarks M Set.univ) hPrefix
  have hA := (prefix_means k hr hp hp' hLoad j.val j.isLt).1 v port (Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
  have hRegion : (Prod.fst : LittleLaw.PacketMark → ℝ) ⁻¹' Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ := by ext packet; simp
  calc
    _ = prefixProcess.rate := hRate
    _ = ∫⁻ sample, prefixProcess.events sample (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ∂
        (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad j.val j.isLt).reference.base.measure :=
      prefixProcess.rate_eq_expected_unitCount
    _ = (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume (Set.Ioc (0 : ℝ) 1) := by
      change (∫⁻ sample, ((native hr hp hp' hLoad j.val j.isLt).events sample j.val (v, port))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)
        ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad j.val j.isLt).reference.base.measure) = _
      simpa only [Measure.map_apply measurable_fst measurableSet_Ioc, hRegion] using hA
    _ = _ := by simp

/-- Physical Little's law with the concrete prescribed rates, rather
than an unspecified stationary marked arrival intensity. -/
theorem calibrated_little_law (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) :
    (∫⁻ sample, FifoPopulationAccounting.countOfWork
      ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample j.val (v, port))
      ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.measure) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) *
        (MeasureCampbell.native k hr hp hp' hLoad j v port).meanDelay := by
  rw [MeasureCampbell.native_little_law, native_rate]
end ButterflyQueues.NativeRateCalibration