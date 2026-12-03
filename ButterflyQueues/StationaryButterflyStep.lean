module
public import ButterflyQueues.MeasurableMerge
public import ButterflyQueues.StationaryRouting
public import ButterflyQueues.StationaryFirstLevel
public import ButterflyQueues.Butterfly

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal

namespace ButterflyQueues.StationaryButterflyStep

open Butterfly TwoSidedMerge

/-- Upstream output streams. Queue stability is a separate, explicit obligation. -/
structure Input (dimension : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  output : Ω → Address dimension → Bool → Stream
  measurable_time : ∀ address port i, Measurable (fun ω => (output ω address port).time i)
  timeShift : ℝ → Ω → Ω
  preserving : ∀ h, MeasurePreserving (timeShift h) μ μ
  offset : ℝ → Ω → Address dimension → Bool → ℤ
  measurable_offset : ∀ h address port, Measurable (fun ω => offset h ω address port)
  covariance : ∀ h ω address port i,
    (output (timeShift h ω) address port).time i =
      (output ω address port).time (i + offset h ω address port) + h

variable {dimension : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def left (input : Input dimension Ω μ) (address : Address dimension) (ω : Ω) : Stream :=
  input.output ω address false

def right (input : Input dimension Ω μ) (stage : Fin dimension)
    (address : Address dimension) (ω : Ω) : Stream :=
  input.output ω (flipBit stage address) true

noncomputable def merged (input : Input dimension Ω μ) (stage : Fin dimension)
    (ω : Ω) (address : Address dimension) : Stream :=
  pointedMerge (left input address ω) (right input stage address ω)

theorem measurable_merged (input : Input dimension Ω μ) (stage : Fin dimension)
    (address : Address dimension) (i : ℤ) :
    Measurable (fun ω => (merged input stage ω address).time i) :=
  measurable_pointedMerge_time _ _ (input.measurable_time address false)
    (input.measurable_time (flipBit stage address) true) i

noncomputable def offset (input : Input dimension Ω μ) (stage : Fin dimension)
    (h : ℝ) (ω : Ω) (address : Address dimension) : ℤ :=
  rank (left input address ω) (right input stage address ω)
    (false, input.offset h ω address false)

theorem measurable_offset (input : Input dimension Ω μ) (stage : Fin dimension)
    (h : ℝ) (address : Address dimension) : Measurable (fun ω => offset input stage h ω address) :=
  measurable_rank_variable _ _ (input.measurable_time address false)
    (input.measurable_time (flipBit stage address) true) _
    (measurable_const.prodMk (input.measurable_offset h address false))

theorem merged_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (h : ℝ) (ω : Ω) (address : Address dimension) (i : ℤ) :
    (merged input stage (input.timeShift h ω) address).time i =
      (merged input stage ω address).time (i + offset input stage h ω address) + h := by
  let offsets : Bool → ℤ := fun port =>
    if port then input.offset h ω (flipBit stage address) true
    else input.offset h ω address false
  have hTime : ∀ index, eventTime
      (left input address (input.timeShift h ω))
      (right input stage address (input.timeShift h ω)) index =
      eventTime (left input address ω) (right input stage address ω)
        (labelShift offsets index) + h := by
    rintro ⟨port, j⟩
    cases port <;> exact input.covariance h ω _ _ j
  have h := pointedMerge_covariance (left input address ω) (right input stage address ω)
    (left input address (input.timeShift h ω))
    (right input stage address (input.timeShift h ω)) h offsets hTime i
  rw [mergeOffset_eq_rank] at h
  exact h

theorem merged_countingMeasure (input : Input dimension Ω μ) (stage : Fin dimension)
    (ω : Ω) (address : Address dimension) :
    countingMeasure (merged input stage ω address) =
      countingMeasure (input.output ω address false) +
        countingMeasure (input.output ω (flipBit stage address) true) :=
  countingMeasure_pointedMerge _ _

abbrev Marks (dimension : ℕ) := Address dimension → ℤ → Bool
abbrev Sample (dimension : ℕ) (Ω : Type*) := Ω × Marks dimension

noncomputable def sampleLaw (p : unitInterval) (μ : Measure Ω) :
    Measure (Sample dimension Ω) := μ.prod (QueueInput.routingInputLaw (Address dimension) p)

noncomputable def timeShift (input : Input dimension Ω μ) (stage : Fin dimension) (h : ℝ)
    (pair : Sample dimension Ω) : Sample dimension Ω :=
  (input.timeShift h pair.1,
    StationaryRouting.shiftFamily pair.2 (offset input stage h pair.1))

theorem timeShift_preserving [SFinite μ] (input : Input dimension Ω μ)
    (stage : Fin dimension) (p : unitInterval) (h : ℝ) :
    MeasurePreserving (timeShift input stage h) (sampleLaw p μ) (sampleLaw p μ) :=
  StationaryRouting.skew_preserving p (input.timeShift h) (input.preserving h)
    (offset input stage h) (measurable_offset input stage h)

noncomputable def increment (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (pair : Sample dimension Ω) (address : Address dimension) (i : ℤ) : ℝ :=
  QueueInput.routedWork port (pair.2 address i) -
    ((merged input stage pair.1 address).time (i + 1) -
      (merged input stage pair.1 address).time i)

noncomputable def waiting (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (pair : Sample dimension Ω) (address : Address dimension) (i : ℤ) : ℝ :=
  Loynes.backwardWorkload (increment input stage port pair address) i

noncomputable def duration (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (pair : Sample dimension Ω) (address : Address dimension) (i : ℤ) : ℝ≥0 :=
  Real.toNNReal (waiting input stage port pair address i + 1)

theorem measurable_increment (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (address : Address dimension) (i : ℤ) :
    Measurable (fun pair => increment input stage port pair address i) :=
  ((measurable_of_countable (QueueInput.routedWork port)).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply address).comp measurable_snd))).sub
      (((measurable_merged input stage address (i + 1)).comp measurable_fst).sub
        ((measurable_merged input stage address i).comp measurable_fst))

theorem measurable_duration (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (address : Address dimension) (i : ℤ) :
    Measurable (fun pair => duration input stage port pair address i) :=
  ((Loynes.measurable_backwardWorkload _ (measurable_increment input stage port address) i).add
    measurable_const).real_toNNReal

theorem duration_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (pair : Sample dimension Ω) (h : ℝ)
    (address : Address dimension) (i : ℤ) :
    duration input stage port (timeShift input stage h pair) address i =
      duration input stage port pair address (i + offset input stage h pair.1 address) := by
  have hIncrement : increment input stage port (timeShift input stage h pair) address =
      fun j => increment input stage port pair address
        (j + offset input stage h pair.1 address) := by
    funext j
    unfold increment
    simp only [timeShift, StationaryRouting.shiftFamily, StationaryRouting.shift,
      merged_covariance]
    rw [show j + 1 + offset input stage h pair.1 address =
      j + offset input stage h pair.1 address + 1 by omega]
    ring
  unfold duration waiting
  rw [hIncrement, Loynes.backwardWorkload_shift]

noncomputable def packets (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (pair : Sample dimension Ω) (address : Address dimension) (i : ℤ) :
    Unit ⊕ MarkedCampbell.Mark :=
  if pair.2 address i = port then
    Sum.inr ((merged input stage pair.1 address).time i,
      duration input stage port pair address i)
  else Sum.inl ()

theorem measurable_packets (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (address : Address dimension) (i : ℤ) :
    Measurable (fun pair => packets input stage port pair address i) := by
  apply Measurable.ite
    ((measurableSet_singleton port).preimage
      ((measurable_pi_apply i).comp ((measurable_pi_apply address).comp measurable_snd)))
  · exact measurable_inr.comp
      (((measurable_merged input stage address i).comp measurable_fst).prodMk
        (measurable_duration input stage port address i))
  · exact measurable_const

def relabel (k : ℤ) : ℤ ≃ ℤ :=
  { toFun := fun i => i + k
    invFun := fun i => i - k
    left_inv := fun i => by change i + k - k = i; omega
    right_inv := fun i => by change i - k + k = i; omega }

theorem packets_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (port : Bool) (pair : Sample dimension Ω) (h : ℝ)
    (address : Address dimension) (i : ℤ) :
    packets input stage port (timeShift input stage h pair) address i =
      Sum.map id (MarkedCampbell.translate h)
        (packets input stage port pair address
          (relabel (offset input stage h pair.1 address) i)) := by
  have hRelabel : relabel (offset input stage h pair.1 address) i =
      i + offset input stage h pair.1 address := rfl
  simp only [packets, hRelabel]
  rw [duration_covariance]
  simp only [timeShift, StationaryRouting.shiftFamily,
    StationaryRouting.shift, merged_covariance]
  split_ifs <;> simp only [Sum.map_inr, Sum.map_inl, id_eq, MarkedCampbell.translate]
  congr 2
  exact add_comm _ _

abbrev Snapshot (dimension : ℕ) := Address dimension → Bool → Measure MarkedCampbell.Mark

noncomputable def snapshot (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) : Snapshot dimension := fun address port =>
  MarkedCampbell.countingMeasure (packets input stage port pair address)

theorem measurable_snapshot (input : Input dimension Ω μ) (stage : Fin dimension) :
    Measurable (snapshot input stage) :=
  measurable_pi_iff.mpr (fun address => measurable_pi_iff.mpr (fun port =>
    MarkedCampbell.measurable_countingMeasure _ (measurable_packets input stage port address)))

noncomputable def translate (h : ℝ) (snapshot : Snapshot dimension) : Snapshot dimension :=
  fun address port => (snapshot address port).map (MarkedCampbell.translate h)

theorem measurable_translate (h : ℝ) : Measurable (@translate dimension h) :=
  measurable_pi_iff.mpr (fun address => measurable_pi_iff.mpr (fun port =>
    (Measure.measurable_map _ (MarkedCampbell.measurable_translate h)).comp
      ((measurable_pi_apply port).comp (measurable_pi_apply address))))

theorem snapshot_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) (h : ℝ) :
    snapshot input stage (timeShift input stage h pair) =
      translate h (snapshot input stage pair) := by
  funext address port
  change MarkedCampbell.countingMeasure (packets input stage port
    (timeShift input stage h pair) address) = _
  have hPackets := funext (packets_covariance input stage port pair h address)
  rw [hPackets]
  exact MarkedCampbell.countingMeasure_translate_relabel _ h
    (relabel (offset input stage h pair.1 address))

/-- A measurable next-level construction with a time-stationary marked law.
The backward-drift condition below is required to interpret the totalized
workload as the actual stable FIFO queue on almost every path. -/
noncomputable def law (input : Input dimension Ω μ) (stage : Fin dimension) (p : unitInterval) :
    Measure (Snapshot dimension) := (sampleLaw p μ).map (snapshot input stage)

theorem law_probability [IsProbabilityMeasure μ] (input : Input dimension Ω μ)
    (stage : Fin dimension) (p : unitInterval) : IsProbabilityMeasure (law input stage p) := by
  unfold law sampleLaw
  infer_instance

theorem law_stationary [SFinite μ] (input : Input dimension Ω μ)
    (stage : Fin dimension) (p : unitInterval) (h : ℝ) :
    (law input stage p).map (translate h) = law input stage p := by
  unfold law
  rw [Measure.map_map (measurable_translate h) (measurable_snapshot input stage)]
  have hFunction : translate h ∘ snapshot input stage =
      snapshot input stage ∘ timeShift input stage h :=
    funext (fun pair => (snapshot_covariance input stage pair h).symm)
  rw [hFunction, ← Measure.map_map (measurable_snapshot input stage)
    (timeShift_preserving input stage p h).measurable,
    (timeShift_preserving input stage p h).map_eq]

theorem waiting_recursion (input : Input dimension Ω μ) (stage : Fin dimension)
    (p : unitInterval) (port : Bool) (address : Address dimension)
    (hDrift : ∀ᵐ pair ∂sampleLaw p μ, ∀ i : ℤ,
      Tendsto (Loynes.pastSum (increment input stage port pair address) i) atTop atBot) :
    ∀ᵐ pair ∂sampleLaw p μ, ∀ i : ℤ,
      0 ≤ waiting input stage port pair address i ∧
      waiting input stage port pair address (i + 1) =
        max 0 (waiting input stage port pair address i +
          increment input stage port pair address i) := by
  filter_upwards [hDrift] with pair hPair
  intro i
  have hBound := fun j => Loynes.pastSum_bounded
    (increment input stage port pair address) j (hPair j)
  exact ⟨Loynes.backwardWorkload_nonneg _ i (hBound i),
    Loynes.backwardWorkload_recursion _ i (hBound i) (hBound (i + 1))⟩

theorem routing_partition (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) (address : Address dimension) :
    ((snapshot input stage pair address false).map Prod.fst) +
      ((snapshot input stage pair address true).map Prod.fst) =
        countingMeasure (merged input stage pair.1 address) := by
  unfold snapshot MarkedCampbell.countingMeasure
  rw [Measure.map_sum measurable_fst.aemeasurable,
    Measure.map_sum measurable_fst.aemeasurable, Measure.sum_add_sum]
  apply congrArg Measure.sum
  funext i
  cases hMark : pair.2 address i <;>
    simp [packets, hMark, MarkedCampbell.eventMeasure,
      Measure.map_dirac' measurable_fst]

end ButterflyQueues.StationaryButterflyStep
