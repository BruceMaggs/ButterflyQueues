module
public import ButterflyQueues.PSCyclePopulationBalance
public import ButterflyQueues.FifoPSFutureComparison
public import ButterflyQueues.PoissonFutureCounts
public import ButterflyQueues.PSReverseInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSStationaryTails
open FiniteCountingWindows

def initial (path : Measure (ℝ × ℝ)) : ℕ := (PSJointQueue.pathState 0 path).length
def arrival (path : Measure (ℝ × ℝ)) : ℕ → ℝ :=
  PoissonFutureStream.stream (LCFSCycles.arrivalProcess path)
def fifo (path : Measure (ℝ × ℝ)) : ℕ → ℝ := FifoInitialState.departure (arrival path) 0
def output (path : Measure (ℝ × ℝ)) : ℕ → ℝ :=
  PoissonFutureStream.stream (LCFSCycles.departureProcess path)
def replay (path : Measure (ℝ × ℝ)) (n : ℕ) : ℝ := output path (initial path + n)

theorem measurable_initial : Measurable initial :=
  FiniteListSpace.measurable_length.comp (PSJointQueue.measurable_pathState 0)

theorem measurable_output : Measurable output :=
  (measurable_pi_iff.mpr PoissonFutureStream.measurable_stream).comp LCFSCycles.measurable_departureProcess

theorem measurable_replay (n : ℕ) : Measurable (fun path => replay path n) := by
  have he : Measurable (fun pair : ℕ × (ℕ → ℝ) => pair.2 pair.1) :=
    measurable_from_prod_countable_right (fun k => measurable_pi_apply k)
  exact he.comp ((measurable_initial.add_const n).prodMk measurable_output)

theorem monotone_replay (path : Measure (ℝ × ℝ)) : Monotone (replay path) := by
  intro i j hij
  exact PoissonFutureStream.monotone _ (Nat.add_le_add_left hij _)

theorem equivalent_output (path : Measure (ℝ × ℝ)) : TailCoupling.Equivalent (replay path) (output path) := by
  refine ⟨0, initial path, ?_⟩
  funext n
  simp only [TailCoupling.drop, replay, Nat.add_zero, Nat.add_comm]

theorem replay_future {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ path ∂PSCycles.pathLaw rate, Tendsto (replay path) atTop atTop := by
  have h := (PSReverseInput.departures_law hr hRate).quasiMeasurePreserving.ae
    (PoissonFutureStream.ae_future hr)
  filter_upwards [h] with path hp
  apply tendsto_atTop.2
  intro b
  filter_upwards [hp.eventually (eventually_ge_atTop b)] with n hn
  exact hn.trans (PoissonFutureStream.monotone _ (Nat.le_add_left n (initial path)))

theorem count_comparison {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (time : ℝ) (hTime : 0 < time) :
    ∀ᵐ path ∂PSCycles.pathLaw rate,
      LCFSCycles.departureProcess path (Ioc 0 time) ≤
        (initial path : ENNReal) + natMeasure (fifo path) (Iic time) := by
  have hPopulation := (PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae
    (FifoPSFutureComparison.source_population_le hr hRate)
  have hInputs := (PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae
    (PoissonFutureCounts.ae_counts hr)
  filter_upwards [PSCyclePopulationBalance.path_balance hr hRate time hTime,
    hPopulation, hInputs] with path hb hp hi
  let Q := FifoPopulationAccounting.population (arrival path) time
  have hQ : Q ≤ ((PSJointQueue.pathState time path).length : ENNReal) := hp time
  have hFinite : Q ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hQ (ENNReal.natCast_lt_top _))
  have hFifo := FifoPopulationAccounting.conservation (arrival path) time
  have hIn : natMeasure (arrival path) (Iic time) = LCFSCycles.arrivalProcess path (Ioc 0 time) := hi time
  rw [hIn] at hFifo
  apply ENNReal.le_of_add_le_add_left hFinite
  calc
    Q + LCFSCycles.departureProcess path (Ioc 0 time) ≤
        ((PSJointQueue.pathState time path).length : ENNReal) +
          LCFSCycles.departureProcess path (Ioc 0 time) := add_le_add hQ le_rfl
    _ = (initial path : ENNReal) + LCFSCycles.arrivalProcess path (Ioc 0 time) := hb.symm
    _ = Q + ((initial path : ENNReal) + natMeasure (fifo path) (Iic time)) := by
      rw [← hFifo]
      dsimp only [Q, fifo]
      ac_rfl

/-- Removing the finitely many initially present jobs from the PS
future outputs gives a chronological stream no earlier than empty FIFO.
The comparison is derived from actual PS paths and conservation. -/
theorem fifo_le_replay {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ path ∂PSCycles.pathLaw rate, ∀ n, fifo path n ≤ replay path n := by
  have hRational : ∀ᵐ path ∂PSCycles.pathLaw rate, ∀ q : ℚ, 0 < (q : ℝ) →
      LCFSCycles.departureProcess path (Ioc 0 (q : ℝ)) ≤
        (initial path : ENNReal) + natMeasure (fifo path) (Iic (q : ℝ)) := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ)
    · exact (count_comparison hr hRate (q : ℝ) hq).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => False.elim (hq h))
  have hOut := PSReverseInput.departures_law hr hRate
  filter_upwards [hRational, hOut.quasiMeasurePreserving.ae (PoissonFutureCounts.ae_positive hr),
    hOut.quasiMeasurePreserving.ae (PoissonFutureCounts.ae_counts hr)] with path hc hp hm
  intro n
  by_contra hn
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_of_not_ge hn)
  have hPos : 0 < (q : ℝ) := (hp (initial path + n)).trans hq1
  have hLower := OrderedNatPoints.count_lower (PoissonFutureStream.monotone (LCFSCycles.departureProcess path))
    (initial path + n)
  have hRaise : natMeasure (output path) (Iic (replay path n)) ≤
      natMeasure (output path) (Iic (q : ℝ)) := measure_mono (Iic_subset_Iic.mpr hq1.le)
  have hUpper := OrderedNatPoints.count_upper
    (TailCoupling.departure_monotone (arrival path) 0) (q : ℝ) n hq2
  have hBad : ((initial path + n + 1 : ℕ) : ENNReal) ≤ ((initial path + n : ℕ) : ENNReal) := by
    calc
      _ ≤ natMeasure (output path) (Iic (replay path n)) := by simpa only [output, replay, Nat.cast_add, Nat.cast_one] using hLower
      _ ≤ natMeasure (output path) (Iic (q : ℝ)) := hRaise
      _ = LCFSCycles.departureProcess path (Ioc 0 (q : ℝ)) := hm q
      _ ≤ (initial path : ENNReal) + natMeasure (fifo path) (Iic (q : ℝ)) := hc q hPos
      _ ≤ (initial path : ENNReal) + (n : ENNReal) := add_le_add le_rfl hUpper
      _ = ((initial path + n : ℕ) : ENNReal) := by rw [Nat.cast_add]
  have hNat := (Nat.cast_le (α := ENNReal)).mp hBad
  omega
end ButterflyQueues.PSStationaryTails
