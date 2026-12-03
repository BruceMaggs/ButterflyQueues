module
public import ButterflyQueues.TwoSidedFifo
public import ButterflyQueues.Campbell
public import ButterflyQueues.StationaryDisplacement

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# A stationary FIFO queue constructed from stationary arrivals

Input data describe arrivals, a measure-preserving real-time shift and the
integer relabeling it induces. No queue state or stationary queue law is an
input. Waiting times and departures are the remote-past FIFO construction.
Their duration marks and population process are proved stationary in real time.
The butterfly's concrete stationary arrival inputs remain to be supplied.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace ButterflyQueues.StationaryFifo

structure Input (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  arrival : Ω → ℤ → ℝ
  measurable_arrival : ∀ i, Measurable (fun ω => arrival ω i)
  ordered : ∀ᵐ ω ∂μ, Monotone (arrival ω)
  future : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => arrival ω (n : ℤ)) atTop atTop
  timeShift : ℝ → Ω → Ω
  preserving : ∀ h, MeasurePreserving (timeShift h) μ μ
  labelShift : ℝ → Ω → ℤ
  covariance : ∀ h ω i,
    arrival (timeShift h ω) i = arrival ω (i + labelShift h ω) + h
  stable : ∀ᵐ ω ∂μ, TwoSidedFifo.BackwardStable (arrival ω)
  finite_time_intensity : IsFiniteMeasureOnCompacts
    (μ.bind (fun ω => Measure.sum (fun i : ℤ => Measure.dirac (arrival ω i))))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def duration (input : Input Ω μ) (ω : Ω) (i : ℤ) : ℝ≥0 :=
  Real.toNNReal (TwoSidedFifo.waiting (input.arrival ω) i + 1)

noncomputable def packets (input : Input Ω μ) (ω : Ω) (i : ℤ) :
    Unit ⊕ LittleLaw.PacketMark :=
  Sum.inr (input.arrival ω i, duration input ω i)

theorem measurable_duration (input : Input Ω μ) (i : ℤ) :
    Measurable (fun ω => duration input ω i) :=
  ((TwoSidedFifo.measurable_waiting input.arrival input.measurable_arrival i).add
    measurable_const).real_toNNReal

theorem measurable_packets (input : Input Ω μ) (i : ℤ) :
    Measurable (fun ω => packets input ω i) :=
  measurable_inr.comp ((input.measurable_arrival i).prodMk (measurable_duration input i))

theorem duration_eq_departure_sub_arrival (input : Input Ω μ) :
    ∀ᵐ ω ∂μ, ∀ i, (duration input ω i : ℝ) =
      TwoSidedFifo.departure (input.arrival ω) i - input.arrival ω i := by
  filter_upwards [input.stable] with ω hStable
  intro i
  have hWaiting := TwoSidedFifo.waiting_nonneg (input.arrival ω) hStable i
  rw [duration, Real.coe_toNNReal _ (by linarith)]
  unfold TwoSidedFifo.departure
  ring

theorem duration_covariance (input : Input Ω μ) (h : ℝ) (ω : Ω) (i : ℤ) :
    duration input (input.timeShift h ω) i = duration input ω (i + input.labelShift h ω) := by
  have hArrival : input.arrival (input.timeShift h ω) =
      fun j => input.arrival ω (j + input.labelShift h ω) + h :=
    funext (input.covariance h ω)
  unfold duration
  rw [hArrival, TwoSidedFifo.waiting_translate, TwoSidedFifo.waiting_relabel]

def relabel (input : Input Ω μ) (h : ℝ) (ω : Ω) : ℤ ≃ ℤ where
  toFun i := i + input.labelShift h ω
  invFun i := i - input.labelShift h ω
  left_inv := by intro i; change i + input.labelShift h ω - input.labelShift h ω = i; omega
  right_inv := by intro i; change i - input.labelShift h ω + input.labelShift h ω = i; omega

@[simp] theorem relabel_apply (input : Input Ω μ) (h : ℝ) (ω : Ω) (i : ℤ) :
    relabel input h ω i = i + input.labelShift h ω := by rfl

theorem packets_covariance (input : Input Ω μ) (h : ℝ) (ω : Ω) (i : ℤ) :
    packets input (input.timeShift h ω) i =
      Sum.map id (MarkedCampbell.translate h) (packets input ω (relabel input h ω i)) := by
  simp only [packets, input.covariance, duration_covariance, Sum.map_inr,
    MarkedCampbell.translate, relabel]
  congr 2
  exact add_comm _ _

theorem counting_time_marginal (input : Input Ω μ) (ω : Ω) :
    (MarkedCampbell.countingMeasure (packets input ω)).map Prod.fst =
      Measure.sum (fun i : ℤ => Measure.dirac (input.arrival ω i)) := by
  rw [MarkedCampbell.countingMeasure, Measure.map_sum measurable_fst.aemeasurable]
  simp only [packets, MarkedCampbell.eventMeasure, Sum.elim_inr,
    Measure.map_dirac' measurable_fst]

theorem time_intensity_eq (input : Input Ω μ) :
    ((μ.bind (fun ω => MarkedCampbell.countingMeasure (packets input ω))).map Prod.fst) =
      μ.bind (fun ω => Measure.sum (fun i : ℤ => Measure.dirac (input.arrival ω i))) := by
  rw [Measure.map_bind
    (MarkedCampbell.measurable_countingMeasure (packets input)
      (measurable_packets input)).aemeasurable
    measurable_fst.aemeasurable]
  congr 1
  funext ω
  exact counting_time_marginal input ω

/-- The actual FIFO duration-marked arrival process, with stationarity proved
from input translation covariance. Its Campbell law is consequently available. -/
noncomputable def stationaryPackets (input : Input Ω μ) :
    MarkedCampbell.StationaryPackets Ω μ := by
  apply MarkedCampbell.StationaryPackets.of_timeShift (packets input) (measurable_packets input)
    input.timeShift input.preserving (relabel input) (packets_covariance input)
  rw [time_intensity_eq]
  exact input.finite_time_intensity

@[simp] theorem stationaryPackets_packets (input : Input Ω μ) :
    (stationaryPackets input).packets = packets input := by rfl

/-- These are the actual constructed departure epochs almost surely. The
nonnegative-duration version gives a total covariant function on null paths too. -/
noncomputable def outputArrival (input : Input Ω μ) (ω : Ω) (i : ℤ) : ℝ :=
  input.arrival ω i + (duration input ω i : ℝ)

theorem outputArrival_eq_departure (input : Input Ω μ) :
    ∀ᵐ ω ∂μ, ∀ i, outputArrival input ω i =
      TwoSidedFifo.departure (input.arrival ω) i := by
  filter_upwards [duration_eq_departure_sub_arrival input] with ω hDuration
  intro i
  rw [outputArrival, hDuration i]
  ring

theorem measurable_outputArrival (input : Input Ω μ) (i : ℤ) :
    Measurable (fun ω => outputArrival input ω i) :=
  (input.measurable_arrival i).add
    (measurable_coe_nnreal_real.comp (measurable_duration input i))

theorem outputArrival_covariance (input : Input Ω μ) (h : ℝ) (ω : Ω) (i : ℤ) :
    outputArrival input (input.timeShift h ω) i =
      outputArrival input ω (i + input.labelShift h ω) + h := by
  simp only [outputArrival, input.covariance, duration_covariance]
  ring

theorem output_time_intensity (input : Input Ω μ) :
    μ.bind (fun ω => Measure.sum (fun i : ℤ => Measure.dirac (outputArrival input ω i))) =
      (stationaryPackets input).intensity.map MarkedCampbell.departureEpoch := by
  rw [MarkedCampbell.StationaryPackets.intensity, stationaryPackets_packets,
    Measure.map_bind
      (MarkedCampbell.measurable_countingMeasure (packets input)
        (measurable_packets input)).aemeasurable
      MarkedCampbell.measurable_departureEpoch.aemeasurable]
  congr 1
  funext ω
  rw [MarkedCampbell.countingMeasure,
    Measure.map_sum MarkedCampbell.measurable_departureEpoch.aemeasurable]
  simp only [packets, MarkedCampbell.eventMeasure, Sum.elim_inr,
    Measure.map_dirac' MarkedCampbell.measurable_departureEpoch,
    MarkedCampbell.departureEpoch, outputArrival]

/-- A stationary FIFO output is a valid stationary input for a second unit
FIFO queue. Both its real-time law and backward drift are derived, rather
than supplied again. -/
noncomputable def outputInput (input : Input Ω μ) : Input Ω μ where
  arrival := outputArrival input
  measurable_arrival := measurable_outputArrival input
  ordered := by
    filter_upwards [input.stable, outputArrival_eq_departure input] with ω hStable hOutput
    rw [funext hOutput]
    apply monotone_int_of_le_succ
    intro i
    have h := TwoSidedFifo.departure_succ_ge (input.arrival ω) hStable i
    linarith
  future := by
    filter_upwards [input.stable, input.future, outputArrival_eq_departure input]
      with ω hStable hFuture hOutput
    apply tendsto_atTop.mpr
    intro bound
    filter_upwards [(tendsto_atTop.mp hFuture) bound] with n hn
    rw [hOutput]
    have h := TwoSidedFifo.arrival_add_one_le_departure (input.arrival ω) hStable (n : ℤ)
    linarith
  timeShift := input.timeShift
  preserving := input.preserving
  labelShift := input.labelShift
  covariance := outputArrival_covariance input
  stable := by
    filter_upwards [input.stable, outputArrival_eq_departure input] with ω hStable hOutput
    have hEquality : outputArrival input ω = TwoSidedFifo.departure (input.arrival ω) :=
      funext hOutput
    rw [hEquality]
    exact TwoSidedFifo.departure_backwardStable (input.arrival ω) hStable
  finite_time_intensity := by
    rw [output_time_intensity]
    exact (stationaryPackets input).departure_intensity_finite

/-- Construct any finite tandem of unit FIFO queues from the same initial
stationary input. No stationary laws for intermediate queues are assumed. -/
noncomputable def tandemInput (input : Input Ω μ) : ℕ → Input Ω μ
  | 0 => input
  | n + 1 => outputInput (tandemInput input n)

/-- The queue population is the number of constructed arrival/sojourn
intervals containing the observation time. -/
noncomputable def population (input : Input Ω μ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i : ℤ, if input.arrival ω i ≤ t ∧ t < input.arrival ω i + (duration input ω i : ℝ)
    then 1 else 0

theorem finite_present_intervals (input : Input Ω μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, Set.Finite {i : ℤ | input.arrival ω i ≤ t ∧
      t < outputArrival input ω i} := by
  filter_upwards [input.stable, input.ordered, input.future, outputArrival_eq_departure input]
    with ω hStable hOrdered hFuture hOutput
  intro t
  let D := TwoSidedFifo.departure (input.arrival ω)
  have hMonotone : Monotone D := by
    apply monotone_int_of_le_succ
    intro i
    have h := TwoSidedFifo.departure_succ_ge (input.arrival ω) hStable i
    linarith
  have hPast := TwoSidedFifo.departure_backwardStable (input.arrival ω) hStable
  obtain ⟨K, hK⟩ := ((tendsto_atBot.mp (hPast 0)) (t - D 0)).exists
  rw [TwoSidedFifo.pastSum_eq] at hK
  simp only [zero_sub] at hK
  have hPastGone : D (-(K : ℤ)) ≤ t := by
    have hNonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  obtain ⟨N, hN⟩ := ((tendsto_atTop.mp hFuture) (t + 1)).exists
  apply (Set.finite_Icc (-(K : ℤ)) (N : ℤ)).subset
  intro i hi
  obtain ⟨hArrive, hPresent⟩ := hi
  rw [hOutput i] at hPresent
  constructor
  · by_contra hLower
    have hGone := (hMonotone (show i ≤ -(K : ℤ) by omega)).trans hPastGone
    exact (not_le_of_gt hPresent) hGone
  · by_contra hUpper
    have hAfter := hOrdered (show (N : ℤ) ≤ i by omega)
    linarith

/-- Stability gives a finite queue population almost surely, simultaneously
at every real observation time. Finite expectation is not asserted here. -/
theorem population_ne_top (input : Input Ω μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, population input t ω ≠ ⊤ := by
  filter_upwards [finite_present_intervals input] with ω hFinite
  intro t
  classical
  have hSet := hFinite t
  unfold population
  rw [tsum_eq_sum (s := hSet.toFinset) (fun i hi => ?_)]
  · apply ENNReal.sum_ne_top.mpr
    intro i _
    split_ifs <;> simp
  · have hNot : ¬(input.arrival ω i ≤ t ∧ t < outputArrival input ω i) := by
      intro h
      exact hi (hSet.mem_toFinset.mpr h)
    exact ite_eq_right hNot

theorem measurable_population (input : Input Ω μ) (t : ℝ) :
    Measurable (population input t) := by
  apply Measurable.tsum
  intro i
  exact Measurable.ite
    ((measurableSet_le (input.measurable_arrival i) measurable_const).inter
      (measurableSet_lt measurable_const
        ((input.measurable_arrival i).add (measurable_coe_nnreal_real.comp
          (measurable_duration input i))))) measurable_const measurable_const

theorem population_covariance (input : Input Ω μ) (h t : ℝ) (ω : Ω) :
    population input (t + h) (input.timeShift h ω) = population input t ω := by
  unfold population
  simp only [input.covariance, duration_covariance]
  have hTerm : ∀ i : ℤ,
      (if input.arrival ω (i + input.labelShift h ω) + h ≤ t + h ∧
        t + h < input.arrival ω (i + input.labelShift h ω) + h +
          (duration input ω (i + input.labelShift h ω) : ℝ) then (1 : ℝ≥0∞) else 0) =
      (if input.arrival ω (i + input.labelShift h ω) ≤ t ∧
        t < input.arrival ω (i + input.labelShift h ω) +
          (duration input ω (i + input.labelShift h ω) : ℝ) then (1 : ℝ≥0∞) else 0) := by
    intro i
    congr 1
    apply propext
    constructor <;> rintro ⟨hA, hB⟩ <;> constructor <;> linarith
  simp_rw [hTerm]
  simpa only [relabel_apply] using (relabel input h ω).tsum_eq (fun i : ℤ =>
    if input.arrival ω i ≤ t ∧ t < input.arrival ω i + (duration input ω i : ℝ)
      then (1 : ℝ≥0∞) else 0)

/-- A stationary real-time population process is obtained from the constructed
FIFO packet durations; it is not supplied as a hypothesis. -/
noncomputable def stationaryPopulation (input : Input Ω μ) : StationaryPopulation Ω μ where
  value := population input
  stationary := by
    intro h
    have hMeasurable : Measurable (fun ω => fun t : ℝ => population input (t + h) ω) :=
      measurable_pi_iff.mpr (fun t => measurable_population input (t + h))
    have hLaw : IdentDistrib (input.timeShift h) id μ μ :=
      ⟨(input.preserving h).measurable.aemeasurable, measurable_id.aemeasurable,
        by simpa using (input.preserving h).map_eq⟩
    have hShifted := hLaw.comp hMeasurable
    have hEq : (fun ω => (fun ω => fun t : ℝ => population input (t + h) ω)
        (input.timeShift h ω)) = fun ω => fun t : ℝ => population input t ω := by
      funext ω t
      exact population_covariance input h t ω
    simpa only [Function.comp_def, id_eq, hEq] using hShifted.symm

end ButterflyQueues.StationaryFifo
