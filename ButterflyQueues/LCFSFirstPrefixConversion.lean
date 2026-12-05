module
public import ButterflyQueues.FifoPrefixAccounting
public import ButterflyQueues.LCFSFinitePopulation
public import ButterflyQueues.LCFSMergedTails
public import ButterflyQueues.RatedButterfly
public import ButterflyQueues.ButterflyComponentLaws
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.LCFSFirstPrefixConversion
open Butterfly ButterflyDecomposition TailCoupling FiniteCountingWindows
variable {k d : ℕ}

def Good (μ : Measure ℝ) : Prop := LCFSPoissonReplay.Regular μ ∧
  Tendsto (fun n : ℕ => BilateralRenewal.anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop ∧
  ∀ n, FifoInitialState.departure (LCFSFinitePopulation.arrival μ 1) 0 n ≤ LCFSStationaryTails.replay μ 1 n

theorem ae_good {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, Good μ := by
  filter_upwards [LCFSPoissonReplay.ae_regular hr hLoad, LCFSPoissonTails.ae_future hr,
    LCFSFinitePopulation.ae_fifo_comparison hr hLoad] with μ hμ hf hc
  exact ⟨hμ, hf, hc⟩

def early (left right : Address k → Measure ℝ) (v : Address k) : ℕ → ℝ :=
  mergeArrivals (FifoInitialState.departure (LCFSFinitePopulation.arrival (left v) 1) 0)
    (FifoInitialState.departure (LCFSFinitePopulation.arrival (right v) 1) 0)

def late (left right : Address k → Measure ℝ) (v : Address k) : ℕ → ℝ :=
  mergeArrivals (LCFSStationaryTails.replay (left v) 1) (LCFSStationaryTails.replay (right v) 1)

def firstFifo (left right : Address k → Measure ℝ) (t : ℝ) : ENNReal :=
  ∑ v : Address k, (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival (left v) 1) t +
    FifoPopulationAccounting.population (LCFSFinitePopulation.arrival (right v) 1) t)

def firstLCFS (left right : Address k → Measure ℝ) (t : ℝ) : ENNReal :=
  ∑ v : Address k, (LCFSFinitePopulation.population (left v) 1 t + LCFSFinitePopulation.population (right v) 1 t)

def rootCount (left right : Address k → Measure ℝ) (t : ℝ) : ENNReal :=
  ∑ v : Address k, (natMeasure (LCFSFinitePopulation.arrival (left v) 1) (Iic t) +
    natMeasure (LCFSFinitePopulation.arrival (right v) 1) (Iic t))

theorem fifo_balance (left right : Address k → Measure ℝ) (t : ℝ) :
    firstFifo left right t + FifoLayerAccounting.inputCount (early left right) t = rootCount left right t := by
  unfold firstFifo FifoLayerAccounting.inputCount rootCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [show natMeasure (early left right v) (Iic t) =
    natMeasure (FifoInitialState.departure (LCFSFinitePopulation.arrival (left v) 1) 0) (Iic t) +
    natMeasure (FifoInitialState.departure (LCFSFinitePopulation.arrival (right v) 1) 0) (Iic t) from
      NatMergePoints.counts_eq (departure_monotone _ 0) (departure_monotone _ 0)
        (FifoLayerAccounting.deadline_future _) (FifoLayerAccounting.deadline_future _) t]
  calc
    _ = (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival (left v) 1) t +
        natMeasure (FifoInitialState.departure (LCFSFinitePopulation.arrival (left v) 1) 0) (Iic t)) +
      (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival (right v) 1) t +
        natMeasure (FifoInitialState.departure (LCFSFinitePopulation.arrival (right v) 1) 0) (Iic t)) := by ac_rfl
    _ = _ := by rw [FifoPopulationAccounting.conservation, FifoPopulationAccounting.conservation]

theorem lcfs_balance (left right : Address k → Measure ℝ)
    (hGood : ∀ v, Good (left v) ∧ Good (right v)) (t : ℝ) :
    firstLCFS left right t + FifoLayerAccounting.inputCount (late left right) t = rootCount left right t := by
  unfold firstLCFS FifoLayerAccounting.inputCount rootCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hL := (hGood v).1
  have hR := (hGood v).2
  rw [show natMeasure (late left right v) (Iic t) = natMeasure (LCFSStationaryTails.replay (left v) 1) (Iic t) +
      natMeasure (LCFSStationaryTails.replay (right v) 1) (Iic t) from
    NatMergePoints.counts_eq (LCFSStationaryTails.replay_monotone _ hL.1 hL.2.1 1)
      (LCFSStationaryTails.replay_monotone _ hR.1 hR.2.1 1)
      (LCFSStationaryTails.replay_future _ hL.1 hL.2.1 1) (LCFSStationaryTails.replay_future _ hR.1 hR.2.1 1) t]
  calc
    _ = (LCFSFinitePopulation.population (left v) 1 t + natMeasure (LCFSStationaryTails.replay (left v) 1) (Iic t)) +
      (LCFSFinitePopulation.population (right v) 1 t + natMeasure (LCFSStationaryTails.replay (right v) 1) (Iic t)) := by ac_rfl
    _ = _ := by rw [LCFSFinitePopulation.conservation _ hL.1 hL.2.1, LCFSFinitePopulation.conservation _ hR.1 hR.2.1]

theorem arrival_future (μ : Measure ℝ) (hGood : Good μ) :
    Tendsto (LCFSFinitePopulation.arrival μ 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hGood.2.1.eventually (eventually_ge_atTop (b + (PoissonSourceDecoder.decode μ).2))] with n hn
  have hA := BilateralRenewal.anchor_monotone (PoissonSourceDecoder.decode μ).1
    (show (n : ℤ) ≤ 1 + (n : ℤ) by omega)
  dsimp only [LCFSFinitePopulation.arrival]
  linarith

theorem arrival_mono (μ : Measure ℝ) : Monotone (LCFSFinitePopulation.arrival μ 1) := by
  intro i j hij
  exact sub_le_sub_right (BilateralRenewal.anchor_monotone _ (by omega : (1 : ℤ) + i ≤ 1 + j)) _

/-- The physical first queues supply every conservation and order
premise of the network conversion theorem. -/
theorem conversion (left right : Address k → Measure ℝ) (hGood : ∀ v, Good (left v) ∧ Good (right v))
    (marks : Fin k → Marks k) (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (t : ℝ) (n : ℕ) (hn : n ≤ k) :
    firstFifo left right t + FifoPrefixAccounting.prefixPopulation (early left right) marks t n hn ≤
      firstLCFS left right t + FifoPrefixAccounting.prefixPopulation (late left right) marks t n hn := by
  apply FifoPrefixAccounting.prefix_conversion _ _ marks hInfinite
    (fun v j => mergeArrivals_mono _ _ _ _ (hGood v).1.2.2 (hGood v).2.2.2 j) t n hn
    _ _ (rootCount left right t) (fifo_balance left right t) (lcfs_balance left right hGood t)
  unfold rootCount
  apply (ENNReal.sum_lt_top.mpr ?_).ne
  intro v hv
  exact ENNReal.add_lt_top.mpr
    ⟨NatMergePoints.left_count_finite (arrival_mono _) (arrival_future _ (hGood v).1) t,
      NatMergePoints.left_count_finite (arrival_mono _) (arrival_future _ (hGood v).2) t⟩

def componentLeft (stage : Fin d) (fixed : Component d 1 (d - 1))
    (sources : LCFSRoutedLayer.Sample (Address d)) (v : Address (d - 1)) : Measure ℝ :=
  LCFSMergedTails.leftInput (assemble fixed v) sources

def componentRight (stage : Fin d) (fixed : Component d 1 (d - 1))
    (sources : LCFSRoutedLayer.Sample (Address d)) (v : Address (d - 1)) : Measure ℝ :=
  LCFSMergedTails.rightInput stage (assemble fixed v) sources

/-- Actual finite first-level FIFO-to-LCFS conversion on the original
Poisson-source and iid local-routing law, for every prefix and observation.
No conservation, departure-order, or mean-bound hypothesis is assumed. -/
theorem ae_butterfly_conversion (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂(LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      ∀ t : ℝ, ∀ n : ℕ, ∀ hn : n ≤ d - 1,
        firstFifo (componentLeft stage fixed pair.1) (componentRight stage fixed pair.1) t +
          FifoPrefixAccounting.prefixPopulation (early (componentLeft stage fixed pair.1)
            (componentRight stage fixed pair.1)) pair.2 t n hn ≤
        firstLCFS (componentLeft stage fixed pair.1) (componentRight stage fixed pair.1) t +
          FifoPrefixAccounting.prefixPopulation (late (componentLeft stage fixed pair.1)
            (componentRight stage fixed pair.1)) pair.2 t n hn := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by unfold LCFSRoutedLayer.law; infer_instance
  have hEval (w : Address d) : MeasurePreserving
      (fun sources : LCFSRoutedLayer.Sample (Address d) => sources w) (LCFSRoutedLayer.law (Address d) rate p)
      (FirstLevelDepartureStreams.samplingLaw rate p) := measurePreserving_eval_infinitePi _ w
  have hData : ∀ᵐ sources ∂LCFSRoutedLayer.law (Address d) rate p,
      ∀ v : Address (d - 1), Good (componentLeft stage fixed sources v) ∧ Good (componentRight stage fixed sources v) := by
    apply ae_all_iff.mpr
    intro v
    exact (((RoutedPoissonSourceLaw.input_preserving hr p false).comp (hEval (assemble fixed v))).quasiMeasurePreserving.ae
      (ae_good (LCFSMergedTails.port_rate_pos hr p hp hp' false) (LCFSRoutedSwitch.port_load rate p hLoad false))).and
      (((RoutedPoissonSourceLaw.input_preserving hr p true).comp (hEval (flipBit stage (assemble fixed v)))).quasiMeasurePreserving.ae
        (ae_good (LCFSMergedTails.port_rate_pos hr p hp hp' true) (LCFSRoutedSwitch.port_load rate p hLoad true)))
  have hd := (Measure.quasiMeasurePreserving_fst
    (μ := LCFSRoutedLayer.law (Address d) rate p) (ν := RatedButterfly.routingLaw (d - 1) p)).ae hData
  have hm := (Measure.quasiMeasurePreserving_snd
    (μ := LCFSRoutedLayer.law (Address d) rate p) (ν := RatedButterfly.routingLaw (d - 1) p)).ae
      (RatedButterfly.ae_all_stages_good (d - 1) p)
  filter_upwards [hd, hm] with pair hGood hMarks
  intro t n hn
  apply conversion _ _ hGood pair.2 ?_ t n hn
  intro s v port
  have hPos : 0 < QueueInput.portProbability p port := by cases port; exact sub_pos.mpr hp'; exact hp
  exact routing_infinite_of_density _ _ hPos ((hMarks s v).2.1 port)
end ButterflyQueues.LCFSFirstPrefixConversion
