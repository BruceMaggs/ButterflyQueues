module
public import ButterflyQueues.PacketJourneyStep
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PacketJourneyCovariance
open Butterfly TwoSidedMerge TailCoupling PacketJourneyStep
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

def packetIndex (a : Stream) (t : ℝ) : ℤ := timeCut a.time t - 1

theorem packetIndex_at_event (a : Stream) (hStrict : StrictMono a.time) (i : ℤ) :
    packetIndex a (a.time i) = i := by rw [packetIndex, cut_at_event a hStrict i]; omega

theorem packetIndex_covariance (a b : Stream) (h : ℝ) (offset : ℤ)
    (hTime : ∀ i, b.time i = a.time (i + offset) + h) (t : ℝ) :
    packetIndex b (t + h) + offset = packetIndex a t := by
  have hCut := cut_covariance a b h offset hTime t
  unfold packetIndex
  omega

theorem measurable_packetIndex (a : Ω → Stream)
    (ha : ∀ i, Measurable (fun sample => (a sample).time i)) (t : Ω → ℝ) (ht : Measurable t) :
    Measurable (fun sample => packetIndex (a sample) (t sample)) :=
  (measurable_timeCut_variable a ha t ht).sub_const 1

theorem arrivalRank_covariance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (h : ℝ) (sample : Ω) (v : Address d) (port : Bool) (i : ℤ) :
    arrivalRank input stage (input.timeShift h sample) v port i +
      StationaryButterflyStep.offset input stage h sample (destination stage v port) =
      arrivalRank input stage sample v port (i + input.offset h sample v port) := by
  let child := destination stage v port
  let offsets : Bool → ℤ := fun b => if b then input.offset h sample (flipBit stage child) true
    else input.offset h sample child false
  have hTime : ∀ label, eventTime
      (StationaryButterflyStep.left input child (input.timeShift h sample))
      (StationaryButterflyStep.right input stage child (input.timeShift h sample)) label =
      eventTime (StationaryButterflyStep.left input child sample)
        (StationaryButterflyStep.right input stage child sample) (labelShift offsets label) + h := by
    rintro ⟨b, j⟩
    cases b <;> exact input.covariance h sample _ _ j
  have hRank := rank_covariance (StationaryButterflyStep.left input child sample)
    (StationaryButterflyStep.right input stage child sample)
    (StationaryButterflyStep.left input child (input.timeShift h sample))
    (StationaryButterflyStep.right input stage child (input.timeShift h sample)) h offsets hTime (port, i)
  rw [mergeOffset_eq_rank] at hRank
  have hParent : offsets port = input.offset h sample v port := by
    cases port <;> simp [offsets, child, destination, flipBit_involutive]
  change rank (StationaryButterflyStep.left input child sample)
      (StationaryButterflyStep.right input stage child sample) (port, i + offsets port) =
    arrivalRank input stage (input.timeShift h sample) v port i +
      StationaryButterflyStep.offset input stage h sample child at hRank
  rw [hParent] at hRank
  exact hRank.symm

theorem outgoingPort_covariance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (h : ℝ) (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    outgoingPort input stage (StationaryButterflyStep.goodTimeShift input stage h pair) v port i =
      outgoingPort input stage pair v port (i + input.offset h pair.val.1 v port) := by
  have hRank := arrivalRank_covariance input stage h pair.val.1 v port i
  change pair.val.2 (destination stage v port)
    (arrivalRank input stage (input.timeShift h pair.val.1) v port i +
      StationaryButterflyStep.offset input stage h pair.val.1 (destination stage v port)) = _
  rw [hRank]
  rfl

theorem nextDeparture_covariance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (h : ℝ) (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    nextDeparture input stage (StationaryButterflyStep.goodTimeShift input stage h pair) v port i =
      nextDeparture input stage pair v port (i + input.offset h pair.val.1 v port) + h := by
  have hRank := arrivalRank_covariance input stage h pair.val.1 v port i
  have hPort := outgoingPort_covariance input stage h pair v port i
  have hArrival : (StationaryButterflyStep.merged input stage (input.timeShift h pair.val.1)
      (destination stage v port)).time =
      (fun j => (StationaryButterflyStep.merged input stage pair.val.1 (destination stage v port)).time
        (j + StationaryButterflyStep.offset input stage h pair.val.1 (destination stage v port)) + h) :=
    funext (StationaryButterflyStep.merged_covariance input stage h pair.val.1 (destination stage v port))
  unfold nextDeparture
  rw [hPort]
  change RoutedFifo.departure
    (StationaryButterflyStep.merged input stage (input.timeShift h pair.val.1) (destination stage v port)).time
    (StationaryRouting.shift (pair.val.2 (destination stage v port))
      (StationaryButterflyStep.offset input stage h pair.val.1 (destination stage v port))) _
    (arrivalRank input stage (input.timeShift h pair.val.1) v port i) = _
  rw [hArrival, RoutedFifo.departure_relabel_translate, hRank]
end ButterflyQueues.PacketJourneyCovariance