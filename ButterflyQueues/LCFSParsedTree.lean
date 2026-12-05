module
public import ButterflyQueues.LCFSTreeClock
public import Mathlib.Data.List.OfFn

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParsedTree
open LCFSBusyTree LCFSTreeParser LCFSTreeClock LCFSEventIteration

theorem sum_getD {α : Type*} [Inhabited α] (f : α → ℕ) (list : List α) :
    (∑ i : Fin list.length, f (list[i.val]?.getD default)) = (list.map f).sum := by
  induction list with
  | nil => simp
  | cons a list ih => simp [Fin.sum_univ_succ]

theorem count_assemble (children : Children) :
    count (assemble children) = 1 + (children.map (fun child => count child.2)).sum := by
  change 1 + (∑ i : Fin children.length, count (children[i.val]?.getD default).2) = _
  exact congrArg (fun n => 1 + n) (sum_getD (fun child : unitInterval × Tree => count child.2) children)

def frameWeight (frame : Frame) : ℕ := 1 + (frame.2.2.map (fun child => count child.2)).sum

def weight (state : LCFSTreeParser.State) : ℕ :=
  (state.2.1.map frameWeight).sum + (state.2.2.map count).sum

theorem weight_arrive (gap : ℝ) (frames : List Frame) :
    ((LCFSTreeParser.arrive gap frames).map frameWeight).sum = (frames.map frameWeight).sum + 1 := by
  cases frames with
  | nil => simp [arrive, fresh, frameWeight]
  | cons parent frames =>
    simp only [arrive_parent, List.map_cons, List.sum_cons, fresh, frameWeight,
      List.map_nil, List.sum_nil]
    omega

theorem weight_close (frames : List Frame) (roots : List Tree) :
    ((close frames roots).1.map frameWeight).sum + ((close frames roots).2.map count).sum =
      (frames.map frameWeight).sum + (roots.map count).sum := by
  cases frames with
  | nil => rfl
  | cons child frames =>
    cases frames with
    | nil => simp [close_root, frameWeight, count_assemble]
    | cons parent frames =>
      simp only [close_child, List.map_cons, List.sum_cons, frameWeight, count_assemble]
      omega

theorem weight_consume (event : Event) (state : LCFSTreeParser.State) :
    weight (consume event state) = weight state + if event.2 then 1 else 0 := by
  rcases event with ⟨time, kind⟩
  cases kind with
  | true => simp only [consume, ↓reduceIte, weight, weight_arrive]; omega
  | false => simp only [consume, Bool.false_eq_true, ↓reduceIte, weight, weight_close, Nat.add_zero]

theorem packet_count_consume (event : Event) (state : LCFSPacketParser.State) :
    (LCFSPacketParser.consume event state).1 = state.1 + if event.2 then 1 else 0 := by
  rcases event with ⟨time, kind⟩
  cases kind <;> simp only [LCFSPacketParser.consume, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- Every arrival contributes one job to the partial forest. Closing a
child moves its whole tree into the parent without changing this count. -/
theorem weight_parse (events : List Event) :
    weight (parse events) = (LCFSPacketParser.parse events).1 := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    simp only [parse, LCFSPacketParser.parse, weight_consume, packet_count_consume, ih]

structure ClosedOnce (state : LCFSTreeParser.State) : Prop where
  root_bound : state.2.2.length ≤ 1
  unfinished : state.2.1 ≠ [] → state.2.2 = []

theorem closedOnce_initial : ClosedOnce (ofHistory Queue.initial) := by
  constructor
  · exact Nat.zero_le 1
  · intro _; rfl

theorem closedOnce_next (sample : LCFSTermination.Raw) (h : ClosedOnce (ofHistory sample.1.1))
    (hMatches : Matches sample.1.1) : ClosedOnce (ofHistory (LCFSTermination.next sample).1.1) := by
  classical
  by_cases hd : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, hd, ↓reduceIte] using h
  · have hNonempty : (ofHistory sample.1.1).2.1 ≠ [] := by
      intro he
      have hLen := service_length _ _ hMatches.service
      rw [he] at hLen
      exact hd hLen.symm
    have hRoots := h.unfinished hNonempty
    by_cases ha : sample.2 < Queue.threshold sample.1.1
    · rw [next_arrival sample hd ha]
      constructor
      · change (ofHistory sample.1.1).2.2.length ≤ 1
        rw [hRoots]; exact Nat.zero_le 1
      · intro _; exact hRoots
    · rw [next_completion sample hd ha]
      obtain ⟨child, frames, he⟩ := List.exists_cons_of_ne_nil hNonempty
      cases frames with
      | nil =>
        constructor
        · change (close (ofHistory sample.1.1).2.1 (ofHistory sample.1.1).2.2).2.length ≤ 1
          rw [he, hRoots, close_root]; exact le_rfl
        · change (close (ofHistory sample.1.1).2.1 (ofHistory sample.1.1).2.2).1 ≠ [] →
            (close (ofHistory sample.1.1).2.1 (ofHistory sample.1.1).2.2).2 = []
          rw [he, close_root]
          simp
      | cons parent frames =>
        constructor
        · change (close (ofHistory sample.1.1).2.1 (ofHistory sample.1.1).2.2).2.length ≤ 1
          rw [he, close_child, hRoots]; exact Nat.zero_le 1
        · change (close (ofHistory sample.1.1).2.1 (ofHistory sample.1.1).2.2).1 ≠ [] →
            (close (ofHistory sample.1.1).2.1 (ofHistory sample.1.1).2.2).2 = []
          rw [he, close_child]
          intro _; exact hRoots

theorem source_closedOnce (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    ClosedOnce (ofHistory ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1) := by
  induction n with
  | zero => exact closedOnce_initial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact closedOnce_next _ ih (source_matches gaps hExists n)

def root (history : Queue.History) : Tree := (ofHistory history).2.2[0]?.getD LCFSDecode.leaf

theorem measurable_root : Measurable root :=
  (FiniteListSpace.measurable_getD 0).comp measurable_ofHistory.snd.snd

theorem returned_single_tree (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    let history := (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1
    (ofHistory history).2.2 = [root history] ∧
      count (root history) = LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0 := by
  let history := (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1
  change (ofHistory history).2.2 = [root history] ∧
    count (root history) = LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0
  have hEmpty := returned_source_frames_empty gaps hExists
  have hWeight := weight_parse history.2.2
  change weight (ofHistory history) = (LCFSPacketParser.ofHistory history).1 at hWeight
  have hCount := LCFSPacketLifetime.returned_count_eq_busyCount gaps hExists
  change (LCFSPacketParser.ofHistory history).1 = _ at hCount
  rw [hCount] at hWeight
  have hBound := (source_closedOnce gaps hExists
    (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))).root_bound
  change (ofHistory history).2.2.length ≤ 1 at hBound
  have hPositive := LCFSSourcePaths.busyCount_positive (BilateralRenewal.anchor gaps) 0
  unfold weight at hWeight
  rw [hEmpty] at hWeight
  simp only [List.map_nil, List.sum_nil, zero_add] at hWeight
  cases he : (ofHistory history).2.2 with
  | nil => rw [he] at hWeight; simp at hWeight; omega
  | cons tree trees =>
    have hNil : trees = [] := by apply List.length_eq_zero_iff.mp; rw [he] at hBound; simp only [List.length_cons] at hBound; omega
    subst trees
    have hRoot : root history = tree := by simp only [root, he, List.getElem?_cons_zero, Option.getD_some]
    rw [hRoot]
    constructor
    · rfl
    · rw [he] at hWeight
      simpa using hWeight

def law (rate : ℝ) : Measure Tree :=
  (LCFSTermination.returnedLaw rate).map (fun sample => root sample.1.1)

theorem law_probability {rate : ℝ} (hr : 0 < rate) : IsProbabilityMeasure (law rate) := by
  have := LCFSTermination.returnedLaw_probability hr
  unfold law
  infer_instance

theorem count_law_from_source {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (law (rate : ℝ)).map count = (EquilibriumExponential.gapProcessLaw rate).map
      (fun gaps => LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0) := by
  have hRoot : Measurable (fun sample : LCFSTermination.Raw => root sample.1.1) :=
    measurable_root.comp measurable_fst.fst
  unfold law
  rw [Measure.map_map LCFSTreeMeasurable.measurable_count hRoot,
    ← LCFSTermination.returnedLaw_from_source hr]
  have hCount : Measurable (count ∘ fun sample : LCFSTermination.Raw => root sample.1.1) :=
    LCFSTreeMeasurable.measurable_count.comp hRoot
  rw [Measure.map_map hCount
    (LCFSTermination.measurable_returned.comp (LCFSTermination.sourceSample_preserving hr).measurable)]
  apply Measure.map_congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
  exact (returned_single_tree gaps (hg 0)).2

/-- The actual parsed tree is independent of the residual exponential
gap and the complete unused source tail at the end of its busy period. -/
theorem restart_joint_law {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    (LCFSTermination.returnedLaw rate).map
      (fun sample : LCFSTermination.Raw => ((root sample.1.1, sample.1.2), sample.2)) =
      ((law rate).prod (tailLaw rate)).prod (expMeasure rate) := by
  let μ := stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
    (Measure.dirac Queue.initial)
  have : IsProbabilityMeasure μ := LCFSStoppedLaw.stoppedHistoryLaw_probability hr hRate
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hLaw : law rate = μ.map root := by
    unfold law μ
    rw [← LCFSStoppedLaw.returned_history_marginal hr hRate]
    have hProjection : Measurable (fun sample : LCFSTermination.Raw => sample.1.1) := measurable_fst.fst
    exact (Measure.map_map measurable_root hProjection).symm
  have hp : MeasurePreserving root μ (μ.map root) := ⟨measurable_root, rfl⟩
  have hProduct := (hp.prod (MeasurePreserving.id (tailLaw rate))).prod
    (MeasurePreserving.id (expMeasure rate))
  rw [LCFSStoppedLaw.returned_joint_law hr hRate, hLaw]
  exact hProduct.map_eq

end ButterflyQueues.LCFSParsedTree
