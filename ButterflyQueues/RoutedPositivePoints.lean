module
public import ButterflyQueues.NatSelectedPoints
public import ButterflyQueues.NativePoissonFuture
public import ButterflyQueues.RoutedPoissonWindows
public import ButterflyQueues.LCFSFinitePopulation
public import ButterflyQueues.LCFSFirstPrefixConversion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RoutedPositivePoints
open BilateralRenewal FiniteCountingWindows

/-- Selecting future local arrivals agrees exactly with restricting
the original routed two-sided input measure to positive time. -/
theorem selected_points (pair : RoutedPoissonWindows.SplitSample) (port : Bool)
    (hPhase : 0 < pair.1.2) (hRoof : pair.1.2 < roof pair.1.1)
    (hInfinite : {n : ℕ | pair.2 (1 + (n : ℤ)) = port}.Infinite) :
    natMeasure (NatRoutingPoints.select (NativePoissonFuture.future pair.1)
      (fun n => pair.2 (1 + (n : ℤ))) port) =
        (RoutedPoissonWindows.splitInput port pair).restrict (Ioi 0) := by
  rw [NatSelectedPoints.points _ _ _ hInfinite]
  symm
  rw [RoutedPoissonWindows.splitInput_eq, Measure.restrict_sum _ measurableSet_Ioi]
  rw [← Measure.sum_comp_equiv (Equiv.addRight (1 : ℤ))
    (fun i : ℤ => ((if pair.2 i = port then Measure.dirac (anchor pair.1.1 i - pair.1.2) else 0) : Measure ℝ).restrict (Ioi 0))]
  rw [LCFSEmptyRoot.sum_int_of_negative_zero _ (fun i hi => ?_)]
  · apply congrArg Measure.sum
    funext n
    change ((if pair.2 ((n : ℤ) + 1) = port then
      Measure.dirac (anchor pair.1.1 ((n : ℤ) + 1) - pair.1.2) else 0) : Measure ℝ).restrict (Ioi 0) = _
    have hPos : 0 < anchor pair.1.1 ((n : ℤ) + 1) - pair.1.2 := by
      have hA := anchor_monotone pair.1.1 (show (1 : ℤ) ≤ (n : ℤ) + 1 by omega)
      have hOne : anchor pair.1.1 1 = roof pair.1.1 := by simp [anchor, roof]
      rw [hOne] at hA
      linarith
    unfold NativePoissonFuture.future
    rw [NativePoissonFuture.cut_eq_one pair.1 hPhase hRoof, add_comm (n : ℤ) 1]
    split_ifs <;> simp only [Measure.restrict_zero, restrict_dirac' measurableSet_Ioi,
      mem_Ioi, show 0 < anchor pair.1.1 (1 + (n : ℤ)) - pair.1.2 by simpa only [add_comm] using hPos,
      ite_true]
  · change ((if pair.2 (i + 1) = port then Measure.dirac (anchor pair.1.1 (i + 1) - pair.1.2) else 0) : Measure ℝ).restrict (Ioi 0) = 0
    have hA := anchor_monotone pair.1.1 (show i + 1 ≤ 0 by omega)
    rw [anchor_zero] at hA
    have hNot : ¬ 0 < anchor pair.1.1 (i + 1) - pair.1.2 := by linarith
    split_ifs <;> simp only [Measure.restrict_zero, restrict_dirac' measurableSet_Ioi,
      mem_Ioi, hNot, ite_false]
theorem ae_poisson_full {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      natMeasure (LCFSFinitePopulation.arrival μ 1) = μ.restrict (Ioi 0) := by
  have hPhase := (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae
    (NativePoissonFuture.ae_phase_strict hr)
  filter_upwards [hPhase, PoissonFutureStream.ae_represents hr] with μ hp hRep
  have hStream : PoissonFutureStream.stream μ = LCFSFinitePopulation.arrival μ 1 := by
    funext n
    unfold PoissonFutureStream.stream PoissonFutureStream.time LCFSFinitePopulation.arrival
    rw [add_comm (n : ℤ) 1]
  rw [hStream] at hRep
  have hPositive (n : ℕ) : 0 < LCFSFinitePopulation.arrival μ 1 n := by
    have hA := anchor_monotone (PoissonSourceDecoder.decode μ).1 (show (1 : ℤ) ≤ 1 + (n : ℤ) by omega)
    have hOne : anchor (PoissonSourceDecoder.decode μ).1 1 = roof (PoissonSourceDecoder.decode μ).1 :=
      by simp [anchor, roof]
    rw [hOne] at hA
    unfold LCFSFinitePopulation.arrival
    linarith [hp.2]
  have hRestr : (natMeasure (LCFSFinitePopulation.arrival μ 1)).restrict (Ioi 0) =
      natMeasure (LCFSFinitePopulation.arrival μ 1) := by
    rw [natMeasure, Measure.restrict_sum _ measurableSet_Ioi]
    apply congrArg Measure.sum
    funext n
    rw [restrict_dirac' measurableSet_Ioi, ite_eq_left (show LCFSFinitePopulation.arrival μ 1 n ∈ Ioi 0 from hPositive n)]
  exact hRestr.symm.trans hRep

theorem selected_eq_decoded (pair : RoutedPoissonWindows.SplitSample) (port : Bool)
    (hPhase : 0 < pair.1.2) (hRoof : pair.1.2 < roof pair.1.1)
    (hInfinite : {n : ℕ | pair.2 (1 + (n : ℤ)) = port}.Infinite)
    (hRep : natMeasure (LCFSFinitePopulation.arrival (RoutedPoissonWindows.splitInput port pair) 1) =
      (RoutedPoissonWindows.splitInput port pair).restrict (Ioi 0)) :
    NatRoutingPoints.select (NativePoissonFuture.future pair.1)
      (fun n => pair.2 (1 + (n : ℤ))) port =
        LCFSFinitePopulation.arrival (RoutedPoissonWindows.splitInput port pair) 1 := by
  apply OrderedNatPoints.eq_of_points_eq ?_ (LCFSFirstPrefixConversion.arrival_mono _)
    ((selected_points pair port hPhase hRoof hInfinite).trans hRep.symm)
  have hFuture : Monotone (NativePoissonFuture.future pair.1) := by
    intro i j hij
    exact sub_le_sub_right (anchor_monotone _ (by omega)) _
  exact hFuture.comp (Nat.nth_strictMono hInfinite).monotone

/-- On the original marked Poisson sample, the FIFO queue's routed
positive-time arrivals are the same indexed arrivals used by the LCFS
comparison. Routing is shifted by the local positive-time origin. -/
theorem ae_selected_eq_decoded {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (port : Bool) :
    ∀ᵐ pair ∂(PoissonOriginCalibration.samplingLaw rate).prod
      (QueueInput.inputLaw (bernoulliMeasure true false p)),
      NatRoutingPoints.select (NativePoissonFuture.future pair.1)
        (fun n => pair.2 (1 + (n : ℤ))) port =
          LCFSFinitePopulation.arrival (RoutedPoissonWindows.splitInput port pair) 1 := by
  have hInput : MeasurePreserving (RoutedPoissonWindows.splitInput port)
      ((PoissonOriginCalibration.samplingLaw rate).prod (QueueInput.inputLaw (bernoulliMeasure true false p)))
      (EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p port)) :=
    (RoutedPoissonSourceLaw.input_preserving hr p port).comp (SourceRoutingFactorization.packPhase_preserving hr p)
  have hPhase := (Measure.quasiMeasurePreserving_fst
    (μ := PoissonOriginCalibration.samplingLaw rate)
    (ν := QueueInput.inputLaw (bernoulliMeasure true false p))).ae (NativePoissonFuture.ae_phase_strict hr)
  have hMarks := (Measure.quasiMeasurePreserving_snd
    (μ := PoissonOriginCalibration.samplingLaw rate)
    (ν := QueueInput.inputLaw (bernoulliMeasure true false p))).ae (RatedButterfly.ae_goodMarks p)
  have hRep := hInput.quasiMeasurePreserving.ae
    (ae_poisson_full (LCFSMergedTails.port_rate_pos hr p hp hp' port))
  filter_upwards [hPhase, hMarks, hRep] with pair hPhase hMarks hRep
  apply selected_eq_decoded pair port hPhase.1 hPhase.2 ?_ hRep
  have hDensity := TailCoupling.density_drop (fun n : ℕ => pair.2 (n : ℤ)) port
    (QueueInput.portProbability p port) 1 (hMarks.2.1 port)
  have hInfinite := routing_infinite_of_density _ _ (FirstLevelDepartureStreams.port_positive p hp hp' port) hDensity
  have hPred : (fun n : ℕ => pair.2 (1 + (n : ℤ)) = port) =
      (fun n : ℕ => pair.2 ((n + 1 : ℕ) : ℤ) = port) := by
    funext n
    rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1]
  rw [hPred]
  exact hInfinite
end ButterflyQueues.RoutedPositivePoints
