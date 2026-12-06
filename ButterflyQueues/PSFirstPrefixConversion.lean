module
public import ButterflyQueues.PSInitialCountAccounting
public import ButterflyQueues.PSBoundaryCoupling
public import ButterflyQueues.LCFSFirstPrefixConversion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PSFirstPrefixConversion
open Butterfly ButterflyDecomposition TailCoupling FiniteCountingWindows
variable {k d : ℕ}

/-- Only the discipline-independent FIFO accounting definitions are
reused from the earlier comparison; the auxiliary queues below are PS. -/
def inputs (paths : Address k → Measure (ℝ × ℝ)) : Address k → Measure ℝ :=
  fun v => LCFSCycles.arrivalProcess (paths v)
def early (left right : Address k → Measure (ℝ × ℝ)) : Inputs k :=
  LCFSFirstPrefixConversion.early (inputs left) (inputs right)
def late (left right : Address k → Measure (ℝ × ℝ)) (v : Address k) : ℕ → ℝ :=
  mergeArrivals (PSStationaryTails.replay (left v)) (PSStationaryTails.replay (right v))
def firstFifo (left right : Address k → Measure (ℝ × ℝ)) (time : ℝ) : ENNReal :=
  LCFSFirstPrefixConversion.firstFifo (inputs left) (inputs right) time
def firstPS (left right : Address k → Measure (ℝ × ℝ)) (time : ℝ) : ENNReal :=
  ∑ v : Address k, (((PSJointQueue.pathState time (left v)).length : ENNReal) +
    ((PSJointQueue.pathState time (right v)).length : ENNReal))
def rootCount (left right : Address k → Measure (ℝ × ℝ)) (time : ℝ) : ENNReal :=
  LCFSFirstPrefixConversion.rootCount (inputs left) (inputs right) time

theorem arrival_eq (path : Measure (ℝ × ℝ)) :
    LCFSFinitePopulation.arrival (LCFSCycles.arrivalProcess path) 1 = PSStationaryTails.arrival path := by
  funext n
  simp only [LCFSFinitePopulation.arrival, PSStationaryTails.arrival,
    PoissonFutureStream.stream, PoissonFutureStream.time, add_comm]

def Good (time : ℝ) (path : Measure (ℝ × ℝ)) : Prop :=
  Tendsto (PSStationaryTails.arrival path) atTop atTop ∧
  Tendsto (PSStationaryTails.replay path) atTop atTop ∧
  (∀ n, PSStationaryTails.fifo path n ≤ PSStationaryTails.replay path n) ∧
  natMeasure (PSStationaryTails.arrival path) (Iic time) ≤
    ((PSJointQueue.pathState time path).length : ENNReal) + natMeasure (PSStationaryTails.replay path) (Iic time)

theorem ae_good {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1) (time : ℝ) :
    ∀ᵐ path ∂PSCycles.pathLaw rate, Good time path := by
  have hArrival := (PSCycleInput.arrivals_law hr hLoad).quasiMeasurePreserving.ae (PoissonFutureStream.ae_future hr)
  filter_upwards [hArrival, PSStationaryTails.replay_future hr hLoad,
    PSStationaryTails.fifo_le_replay hr hLoad, PSInitialCountAccounting.upper_balance hr hLoad time]
      with path ha hf hc hb
  exact ⟨ha, hf, hc, hb⟩

theorem fifo_balance (left right : Address k → Measure (ℝ × ℝ)) (time : ℝ) :
    firstFifo left right time + FifoLayerAccounting.inputCount (early left right) time = rootCount left right time :=
  LCFSFirstPrefixConversion.fifo_balance (inputs left) (inputs right) time

theorem ps_upper_balance (left right : Address k → Measure (ℝ × ℝ)) (time : ℝ)
    (hGood : ∀ v, Good time (left v) ∧ Good time (right v)) :
    rootCount left right time ≤ firstPS left right time + FifoLayerAccounting.inputCount (late left right) time := by
  unfold rootCount LCFSFirstPrefixConversion.rootCount firstPS FifoLayerAccounting.inputCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  rw [show natMeasure (late left right v) (Iic time) =
      natMeasure (PSStationaryTails.replay (left v)) (Iic time) +
        natMeasure (PSStationaryTails.replay (right v)) (Iic time) from
    NatMergePoints.counts_eq (PSStationaryTails.monotone_replay _) (PSStationaryTails.monotone_replay _)
      (hGood v).1.2.1 (hGood v).2.2.1 time]
  simp only [inputs, arrival_eq]
  have h := add_le_add (hGood v).1.2.2.2 (hGood v).2.2.2.2
  simpa only [add_assoc, add_comm, add_left_comm] using h

theorem prefix_comparison (left right : Address k → Measure (ℝ × ℝ)) (marks : Fin k → Marks k)
    (time : ℝ) (hGood : ∀ v, Good time (left v) ∧ Good time (right v))
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite) (n : ℕ) (hn : n ≤ k) :
    firstFifo left right time + FifoPrefixAccounting.prefixPopulation (early left right) marks time n hn ≤
      firstPS left right time + FifoPrefixAccounting.prefixPopulation (late left right) marks time n hn := by
  have hOrder (v : Address k) (j : ℕ) : early left right v j ≤ late left right v j := by
    unfold early LCFSFirstPrefixConversion.early inputs late
    simp only [arrival_eq]
    exact mergeArrivals_mono _ _ _ _ (hGood v).1.2.2.1 (hGood v).2.2.2.1 j
  have hFinite : rootCount left right time ≠ ⊤ := by
    unfold rootCount LCFSFirstPrefixConversion.rootCount inputs
    simp only [arrival_eq]
    apply ENNReal.sum_ne_top.mpr
    intro v hv
    exact ENNReal.add_ne_top.mpr
      ⟨(NatMergePoints.left_count_finite (PoissonFutureStream.monotone _) (hGood v).1.1 time).ne,
       (NatMergePoints.left_count_finite (PoissonFutureStream.monotone _) (hGood v).2.1 time).ne⟩
  exact FifoPrefixAccounting.prefix_conversion_upper _ _ _ hInfinite hOrder time n hn _ _ _
    (fifo_balance left right time) (ps_upper_balance left right time hGood) hFinite

def componentLeft (fixed : Component d 1 (d - 1))
    (sample : PSAuxiliaryLayer.Sample (Address d)) (v : Address (d - 1)) : Measure (ℝ × ℝ) :=
  sample (assemble fixed v) false
def componentRight (stage : Fin d) (fixed : Component d 1 (d - 1))
    (sample : PSAuxiliaryLayer.Sample (Address d)) (v : Address (d - 1)) : Measure (ℝ × ℝ) :=
  sample (flipBit stage (assemble fixed v)) true

theorem ae_butterfly_conversion (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (time : ℝ) :
    ∀ᵐ pair ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      ∀ n : ℕ, ∀ hn : n ≤ d - 1,
        firstFifo (componentLeft fixed pair.1) (componentRight stage fixed pair.1) time +
          FifoPrefixAccounting.prefixPopulation (early (componentLeft fixed pair.1)
            (componentRight stage fixed pair.1)) pair.2 time n hn ≤
        firstPS (componentLeft fixed pair.1) (componentRight stage fixed pair.1) time +
          FifoPrefixAccounting.prefixPopulation (late (componentLeft fixed pair.1)
            (componentRight stage fixed pair.1)) pair.2 time n hn := by
  have hGood : ∀ᵐ sample ∂PSAuxiliaryLayer.law (Address d) rate p, ∀ v : Address (d - 1),
      Good time (componentLeft fixed sample v) ∧ Good time (componentRight stage fixed sample v) := by
    apply ae_all_iff.mpr
    intro v
    exact ((PSBoundaryCoupling.port_preserving rate p hLoad (assemble fixed v) false
      (PSBoundaryCoupling.port_rate_pos hr p hp hp' false)).quasiMeasurePreserving.ae
        (ae_good (PSBoundaryCoupling.port_rate_pos hr p hp hp' false)
          (PSAuxiliarySwitch.port_load rate p hLoad false) time)).and
      ((PSBoundaryCoupling.port_preserving rate p hLoad (flipBit stage (assemble fixed v)) true
        (PSBoundaryCoupling.port_rate_pos hr p hp hp' true)).quasiMeasurePreserving.ae
          (ae_good (PSBoundaryCoupling.port_rate_pos hr p hp hp' true)
            (PSAuxiliarySwitch.port_load rate p hLoad true) time))
  have hData := (Measure.quasiMeasurePreserving_fst
    (μ := PSAuxiliaryLayer.law (Address d) rate p) (ν := RatedButterfly.routingLaw (d - 1) p)).ae hGood
  have hMarks := (Measure.quasiMeasurePreserving_snd
    (μ := PSAuxiliaryLayer.law (Address d) rate p) (ν := RatedButterfly.routingLaw (d - 1) p)).ae
      (RatedButterfly.ae_all_stages_good (d - 1) p)
  filter_upwards [hData, hMarks] with pair hg hm
  intro n hn
  apply prefix_comparison _ _ _ time hg _ n hn
  intro s v port
  exact routing_infinite_of_density _ _ (FirstLevelDepartureStreams.port_positive p hp hp' port)
    ((hm s v).2.1 port)
end ButterflyQueues.PSFirstPrefixConversion
