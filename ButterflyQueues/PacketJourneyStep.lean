module
public import ButterflyQueues.AlmostSureMeasureIdentity
public import ButterflyQueues.SFinitePacketKernel
public import ButterflyQueues.BilateralMergeRestriction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PacketJourneyStep
open Butterfly TwoSidedMerge TailCoupling
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_timeCut_variable (a : Ω → Stream)
    (ha : ∀ i, Measurable (fun sample => (a sample).time i))
    (t : Ω → ℝ) (ht : Measurable t) : Measurable (fun sample => timeCut (a sample).time (t sample)) := by
  apply measurable_to_countable'
  intro i
  have hSet : {sample | timeCut (a sample).time (t sample) = i} =
      {sample | (a sample).time (i - 1) ≤ t sample ∧ t sample < (a sample).time i} := by
    ext sample
    change (timeCut (a sample).time (t sample) = i) ↔
      ((a sample).time (i - 1) ≤ t sample ∧ t sample < (a sample).time i)
    constructor
    · intro h
      constructor
      · apply le_of_not_gt
        intro hPast
        have := (timeCut_spec (a sample) (t sample) (i - 1)).mp hPast
        omega
      · exact (timeCut_spec (a sample) (t sample) i).mpr (by omega)
    · rintro ⟨hPast, hFuture⟩
      have hLe := (timeCut_spec (a sample) (t sample) i).mp hFuture
      have hNot : ¬ timeCut (a sample).time (t sample) ≤ i - 1 := by
        intro h
        exact not_lt_of_ge hPast ((timeCut_spec (a sample) (t sample) (i - 1)).mpr h)
      omega
  change MeasurableSet {sample | timeCut (a sample).time (t sample) = i}
  rw [hSet]
  exact (measurableSet_le (ha (i - 1)) ht).inter (measurableSet_lt ht (ha i))

theorem cut_at_event (a : Stream) (hStrict : StrictMono a.time) (i : ℤ) :
    timeCut a.time (a.time i) = i + 1 := by
  have hLe := (timeCut_spec a (a.time i) (i + 1)).mp (hStrict (by omega))
  have hNot : ¬ timeCut a.time (a.time i) ≤ i := by
    intro h
    exact (lt_irrefl (a.time i)) ((timeCut_spec a (a.time i) i).mpr h)
  omega

theorem cut_covariance (a b : Stream) (h : ℝ) (offset : ℤ)
    (hTime : ∀ i, b.time i = a.time (i + offset) + h) (t : ℝ) :
    timeCut b.time (t + h) + offset = timeCut a.time t := by
  have hLe : timeCut a.time t ≤ timeCut b.time (t + h) + offset := by
    apply (timeCut_spec a t _).mp
    have hFuture := (timeCut_spec b (t + h) (timeCut b.time (t + h))).mpr le_rfl
    rw [hTime] at hFuture
    linarith
  have hRev : timeCut b.time (t + h) ≤ timeCut a.time t - offset := by
    apply (timeCut_spec b (t + h) _).mp
    rw [hTime, sub_add_cancel]
    linarith [(timeCut_spec a t (timeCut a.time t)).mpr le_rfl]
  omega

/-- The rank of an incoming packet transforms by the same integer
translation as the merged arrival sequence, including tied event times. -/
theorem rank_covariance (left right newLeft newRight : Stream) (h : ℝ) (offset : Bool → ℤ)
    (hTime : ∀ label, eventTime newLeft newRight label = eventTime left right (labelShift offset label) + h)
    (label : Bool × ℤ) :
    rank left right (labelShift offset label) = rank newLeft newRight label +
      mergeOffset left right newLeft newRight h offset hTime := by
  let e := (pointedEnumeration newLeft newRight).trans
    ((eventShift left right newLeft newRight h offset hTime).trans (pointedEnumeration left right).symm)
  have hE := int_orderIso_apply e (rank newLeft newRight label)
  have hRank (l r : Stream) (label : Bool × ℤ) :
      rank l r label = (pointedEnumeration l r).symm (ofLabel l r label) := by
    simp [pointedEnumeration, rank_eq, sub_eq_add_neg]
  have hAt : e (rank newLeft newRight label) = rank left right (labelShift offset label) := by
    rw [hRank newLeft newRight label]
    simp only [e, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    rw [hRank left right (labelShift offset label)]
    rfl
  rw [hAt] at hE
  exact hE

def destination {d : ℕ} (stage : Fin d) (v : Address d) (port : Bool) : Address d :=
  if port then flipBit stage v else v

variable {d : ℕ} {μ : Measure Ω}

def arrivalRank (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : Ω) (v : Address d) (port : Bool) (i : ℤ) : ℤ :=
  rank (StationaryButterflyStep.left input (destination stage v port) sample)
    (StationaryButterflyStep.right input stage (destination stage v port) sample) (port, i)

/-- A packet's next local arrival label is its merge rank, and its arrival
epoch is precisely its actual departure epoch at the preceding switch. -/
theorem arrivalRank_time (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : Ω) (v : Address d) (port : Bool) (i : ℤ) :
    (StationaryButterflyStep.merged input stage sample (destination stage v port)).time
      (arrivalRank input stage sample v port i) = (input.output sample v port).time i := by
  rw [StationaryButterflyStep.merged, arrivalRank, Bilateral.merge_time_rank]
  cases port
  · rfl
  · simp only [destination, ite_true, StationaryButterflyStep.right, eventTime, flipBit_involutive]

theorem measurable_arrivalRank (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (v : Address d) (port : Bool) (i : ℤ) : Measurable (fun sample => arrivalRank input stage sample v port i) :=
  measurable_rank _ _ (input.measurable_time _ false) (input.measurable_time _ true) (port, i)
def outgoingPort (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) : Bool :=
  pair.val.2 (destination stage v port) (arrivalRank input stage pair.val.1 v port i)

def nextDeparture (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) : ℝ :=
  RoutedFifo.departure (StationaryButterflyStep.merged input stage pair.val.1 (destination stage v port)).time
    (pair.val.2 (destination stage v port)) (outgoingPort input stage pair v port i)
    (arrivalRank input stage pair.val.1 v port i)

/-- The forwarding decision is made at the packet's new local arrival
index; it is not attached to an external packet identity. -/
theorem nextDeparture_eq_output (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    nextDeparture input stage pair v port i =
      (StationaryButterflyStep.regularOutput input stage pair (destination stage v port)
        (outgoingPort input stage pair v port i)).time
        (BilateralSelection.selectedRank (pair.val.2 (destination stage v port))
          (outgoingPort input stage pair v port i) (arrivalRank input stage pair.val.1 v port i)) := by
  change RoutedFifo.departure _ _ _ _ = RoutedFifo.departure _ _ _
    (BilateralSelection.index _ _ (BilateralSelection.selectedRank _ _ _))
  have hMark : pair.val.2 (destination stage v port) (arrivalRank input stage pair.val.1 v port i) =
      outgoingPort input stage pair v port i := rfl
  rw [BilateralSelection.index_selectedRank _ _ _ hMark]

theorem nextDeparture_release (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    (input.output pair.val.1 v port).time i + 1 ≤ nextDeparture input stage pair v port i := by
  have hNonneg := Loynes.backwardWorkload_nonneg
    (RoutedFifo.increment (StationaryButterflyStep.merged input stage pair.val.1 (destination stage v port)).time
      (pair.val.2 (destination stage v port)) (outgoingPort input stage pair v port i))
    (arrivalRank input stage pair.val.1 v port i)
    ((pair.property (destination stage v port) (outgoingPort input stage pair v port i)).2 _)
  unfold nextDeparture RoutedFifo.departure
  rw [arrivalRank_time]
  change 0 ≤ RoutedFifo.waiting _ _ _ _ at hNonneg
  linarith

theorem measurable_outgoingPort (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (v : Address d) (port : Bool) (i : ℤ) :
    Measurable (fun pair => outgoingPort input stage pair v port i) := by
  exact BilateralSelection.measurable_integer_eval
    (fun pair : StationaryButterflyStep.GoodSample input stage => pair.val.2 (destination stage v port))
    (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply (destination stage v port)).comp
      (measurable_snd.comp measurable_subtypeVal)))
    _ ((measurable_arrivalRank input stage v port i).comp (measurable_fst.comp measurable_subtypeVal))

theorem measurable_nextDeparture (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (v : Address d) (port : Bool) (i : ℤ) :
    Measurable (fun pair => nextDeparture input stage pair v port i) := by
  let marks : StationaryButterflyStep.GoodSample input stage → ℤ → Bool :=
    fun pair => pair.val.2 (destination stage v port)
  have hm (j : ℤ) : Measurable (fun pair => marks pair j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply (destination stage v port)).comp
      (measurable_snd.comp measurable_subtypeVal))
  have hRank : Measurable (fun pair : StationaryButterflyStep.GoodSample input stage =>
      arrivalRank input stage pair.val.1 v port i) :=
    (measurable_arrivalRank input stage v port i).comp (measurable_fst.comp measurable_subtypeVal)
  have hLabel (b : Bool) : Measurable (fun pair : StationaryButterflyStep.GoodSample input stage =>
      BilateralSelection.selectedRank (marks pair) b (arrivalRank input stage pair.val.1 v port i)) :=
    BilateralSelection.measurable_integer_eval _
      (BilateralSelection.measurable_selectedRank marks hm b) _ hRank
  have hLabelEval : Measurable (fun data : Bool × StationaryButterflyStep.GoodSample input stage =>
      BilateralSelection.selectedRank (marks data.2) data.1 (arrivalRank input stage data.2.val.1 v port i)) :=
    measurable_from_prod_countable_right hLabel
  have hPort := measurable_outgoingPort input stage v port i
  have hChosen := hLabelEval.comp (hPort.prodMk measurable_id)
  have hEval : Measurable (fun data : (Bool × ℤ) × StationaryButterflyStep.GoodSample input stage =>
      StationaryButterflyStep.indexedOutput input stage data.2.val (destination stage v port) data.1.1 data.1.2) :=
    measurable_from_prod_countable_right (fun label =>
      (StationaryButterflyStep.measurable_indexedOutput input stage (destination stage v port) label.1 label.2).comp measurable_subtypeVal)
  have hEq : (fun pair => nextDeparture input stage pair v port i) =
      (fun pair : StationaryButterflyStep.GoodSample input stage =>
        StationaryButterflyStep.indexedOutput input stage pair.val (destination stage v port)
          (outgoingPort input stage pair v port i)
          (BilateralSelection.selectedRank (marks pair) (outgoingPort input stage pair v port i)
            (arrivalRank input stage pair.val.1 v port i))) :=
    funext (fun pair => nextDeparture_eq_output input stage pair v port i)
  have hResult : Measurable (fun pair : StationaryButterflyStep.GoodSample input stage =>
      StationaryButterflyStep.indexedOutput input stage pair.val (destination stage v port)
        (outgoingPort input stage pair v port i)
        (BilateralSelection.selectedRank (marks pair) (outgoingPort input stage pair v port i)
          (arrivalRank input stage pair.val.1 v port i))) :=
    by
      have hDirect := hEval.comp ((hPort.prodMk hChosen).prodMk measurable_id)
      simp only [Function.comp_def, id_eq] at hDirect
      with_reducible exact hDirect
  exact hEq.symm ▸ hResult
end ButterflyQueues.PacketJourneyStep