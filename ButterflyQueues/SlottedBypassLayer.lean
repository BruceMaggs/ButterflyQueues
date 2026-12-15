module
public import ButterflyQueues.SlottedBilateralAlignment
public import ButterflyQueues.BypassStationaryState
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedBypassLayer
open Butterfly TwoSidedMerge SlottedTime SlottedBypassRounding SlottedBilateralAlignment
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

/-- Actual asynchronous output streams, indexed on the corresponding
continuous stationary streams. Only their ceilings are required to agree. -/
structure Coupling (c : Clock) (old : StationaryLayerClosure.Layer d rate p) where
  output : old.Sample → Address d → Bool → Stream
  measurable_time : ∀ v port i, Measurable (fun sample => (output sample v port).time i)
  upper_eq : ∀ sample v port i,
    upper c ((output sample v port).time i) = upper c ((old.input.output sample v port).time i)
  covariance : ∀ (k : ℤ) sample v port i,
    (output (old.input.timeShift ((k : ℝ) / c.slots) sample) v port).time i =
      (output sample v port).time (i + old.input.offset ((k : ℝ) / c.slots) sample v port) +
        (k : ℝ) / c.slots

def boundary (c : Clock) (old : StationaryLayerClosure.Layer d rate p) : Coupling c old where
  output := old.input.output
  measurable_time := old.input.measurable_time
  upper_eq _ _ _ _ := rfl
  covariance k := old.input.covariance ((k : ℝ) / c.slots)

variable {c : Clock} {old : StationaryLayerClosure.Layer d rate p}

def merged (C : Coupling c old) (stage : Fin d) (sample : old.Sample) (v : Address d) : Stream :=
  pointedMerge (C.output sample v false) (C.output sample (flipBit stage v) true)

theorem measurable_merged (C : Coupling c old) (stage : Fin d) (v : Address d) (i : ℤ) :
    Measurable (fun sample => (merged C stage sample v).time i) :=
  measurable_pointedMerge_time _ _ (C.measurable_time v false)
    (C.measurable_time (flipBit stage v) true) i

theorem points_eq_of_upper_eq (c : Clock) (s r : Stream)
    (h : ∀ i, upper c (s.time i) = upper c (r.time i)) :
    (countingMeasure s).map (upper c) = (countingMeasure r).map (upper c) := by
  rw [← upperStream_points, ← upperStream_points]
  change (Measure.sum fun i => Measure.dirac (upper c (s.time i))) =
    Measure.sum (fun i => Measure.dirac (upper c (r.time i)))
  congr 1
  funext i
  rw [h i]

theorem merged_points (C : Coupling c old) (stage : Fin d) (sample : old.Sample) (v : Address d) :
    (countingMeasure (StationaryButterflyStep.merged old.input stage sample v)).map (upper c) =
      (countingMeasure (merged C stage sample v)).map (upper c) := by
  apply merge_points
  · exact points_eq_of_upper_eq c _ _ (fun i => (C.upper_eq sample v false i).symm)
  · exact points_eq_of_upper_eq c _ _ (fun i => (C.upper_eq sample (flipBit stage v) true i).symm)

/-- Actual merged arrivals, reindexed by the continuous stream's slot ranks.
The reindexing changes origins, not the order of real arrival times. -/
def arrivals (C : Coupling c old) (stage : Fin d) (sample : old.Sample) (v : Address d) : Stream :=
  align c (StationaryButterflyStep.merged old.input stage sample v) (merged C stage sample v)

theorem arrivals_upper (C : Coupling c old) (stage : Fin d) (sample : old.Sample) (v : Address d) (i : ℤ) :
    upper c ((arrivals C stage sample v).time i) =
      upper c ((StationaryButterflyStep.merged old.input stage sample v).time i) :=
  align_upper c _ _ (merged_points C stage sample v) i

theorem arrivals_points (C : Coupling c old) (stage : Fin d) (sample : old.Sample) (v : Address d) :
    countingMeasure (arrivals C stage sample v) =
      countingMeasure (C.output sample v false) + countingMeasure (C.output sample (flipBit stage v) true) := by
  rw [arrivals, align_points]
  exact countingMeasure_pointedMerge _ _

theorem measurable_arrivals (C : Coupling c old) (stage : Fin d) (v : Address d) (i : ℤ) :
    Measurable (fun sample => (arrivals C stage sample v).time i) :=
  measurable_align_time c _ _ (StationaryButterflyStep.measurable_merged old.input stage v)
    (measurable_merged C stage v) i

theorem arrivals_covariance (C : Coupling c old) (stage : Fin d) (k : ℤ)
    (sample : old.Sample) (v : Address d) (i : ℤ) :
    (arrivals C stage (old.input.timeShift ((k : ℝ) / c.slots) sample) v).time i =
      (arrivals C stage sample v).time
        (i + StationaryButterflyStep.offset old.input stage ((k : ℝ) / c.slots) sample v) +
          (k : ℝ) / c.slots := by
  let h : ℝ := (k : ℝ) / c.slots
  let shifted := old.input.timeShift h sample
  let os : Bool → ℤ := fun port => if port then old.input.offset h sample (flipBit stage v) true
    else old.input.offset h sample v false
  have hTime : ∀ index, eventTime (C.output shifted v false)
      (C.output shifted (flipBit stage v) true) index =
      eventTime (C.output sample v false) (C.output sample (flipBit stage v) true)
        (labelShift os index) + h := by
    rintro ⟨port, j⟩
    cases port <;> exact C.covariance k sample _ _ j
  let q := mergeOffset (C.output sample v false) (C.output sample (flipBit stage v) true)
    (C.output shifted v false) (C.output shifted (flipBit stage v) true) h os hTime
  have hm (j : ℤ) : (merged C stage shifted v).time j =
      (merged C stage sample v).time (j + q) + h :=
    pointedMerge_covariance _ _ _ _ h os hTime j
  exact align_covariance c k _ _ _ _ (merged_points C stage sample v)
    (StationaryButterflyStep.offset old.input stage h sample v) q
    (StationaryButterflyStep.merged_covariance old.input stage h sample v) hm i

def nextOutput (C : Coupling c old) (stage : Fin d)
    (sample : BypassStationaryLayer.GoodSample old.input stage) (v : Address d) (port : Bool) : Stream :=
  if port then upperStream c (BypassStationaryLayer.regularOutput old.input stage sample v true)
  else BilateralSelection.selectedStream (arrivals C stage sample.val.1 v)
    (sample.val.2 v) false (sample.property.1 v false)

theorem measurable_nextOutput (C : Coupling c old) (stage : Fin d) (v : Address d) (port : Bool) (i : ℤ) :
    Measurable (fun sample => (nextOutput C stage sample v port).time i) := by
  cases port
  · change Measurable (fun sample : BypassStationaryLayer.GoodSample old.input stage =>
      (arrivals C stage sample.val.1 v).time (BilateralSelection.index (sample.val.2 v) false i))
    exact BilateralSelection.measurable_integer_eval _
      (fun j => (measurable_arrivals C stage v j).comp (measurable_fst.comp measurable_subtypeVal)) _
      ((BilateralSelection.measurable_index
        (fun pair : StationaryButterflyStep.Sample d old.Sample => pair.2 v)
        (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_snd)) false i).comp measurable_subtypeVal)
  · exact (measurable_upper c).comp
      ((BypassStationaryLayer.measurable_indexedOutput old.input stage v true i).comp measurable_subtypeVal)

theorem nextOutput_covariance (C : Coupling c old) (stage : Fin d) (k : ℤ)
    (sample : BypassStationaryLayer.GoodSample old.input stage) (v : Address d) (port : Bool) (i : ℤ) :
    (nextOutput C stage (BypassStationaryLayer.shift old.input stage ((k : ℝ) / c.slots) sample) v port).time i =
      (nextOutput C stage sample v port).time
        (i + StationaryButterflyStep.outputOffset old.input stage ((k : ℝ) / c.slots) sample.val v port) +
          (k : ℝ) / c.slots := by
  let h : ℝ := (k : ℝ) / c.slots
  cases port
  · change (arrivals C stage (old.input.timeShift h sample.val.1) v).time
      (BilateralSelection.index (StationaryRouting.shift (sample.val.2 v)
        (StationaryButterflyStep.offset old.input stage h sample.val.1 v)) false i) = _
    rw [arrivals_covariance]
    rw [BilateralSelection.index_shift _ _ _ (sample.property.1 v false)
      (BilateralSelection.recurs_shift _ _ _ (sample.property.1 v false))]
    rfl
  · change upper c (BypassStationaryLayer.indexedOutput old.input stage
      (StationaryButterflyStep.timeShift old.input stage h sample.val) v true i) = _
    rw [BypassStationaryLayer.indexedOutput_covariance old.input stage h sample.val v true
      (sample.property.1 v true), upper_grid_translate]
    rfl

def next (C : Coupling c old) (stage : Fin d) (hr : 0 < rate) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    Coupling c (BypassStationaryLayer.next hr hp hp' hLoad old stage) where
  output := nextOutput C stage
  measurable_time := measurable_nextOutput C stage
  upper_eq sample v port i := by
    cases port
    · exact arrivals_upper C stage sample.val.1 v (BilateralSelection.index (sample.val.2 v) false i)
    · exact upper_idempotent c _
  covariance := nextOutput_covariance C stage

/-- Every transmitting queue satisfies the physical slotted FIFO recurrence
on its own asynchronous arrival subsequence, on every constructed sample. -/
theorem diagonal_recursion (C : Coupling c old) (stage : Fin d)
    (sample : BypassStationaryLayer.GoodSample old.input stage) (v : Address d) (i : ℤ) :
    (nextOutput C stage sample v true).time (i + 1) =
      max (upper c ((arrivals C stage sample.val.1 v).time
        (BilateralSelection.index (sample.val.2 v) true (i + 1))))
        ((nextOutput C stage sample v true).time i) + 1 := by
  change upper c (BypassStationaryLayer.indexedOutput old.input stage sample.val v true (i + 1)) = _
  rw [BypassStationaryLayer.diagonal_fifo_recursion, upper_add_one, (upper_mono c).map_max]
  rw [arrivals_upper]
  rfl

end ButterflyQueues.SlottedBypassLayer
