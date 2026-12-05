module
public import ButterflyQueues.LCFSChildEmbedding
public import ButterflyQueues.LCFSParsedTree

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChildTreeEmbedding
open LCFSTreeParser LCFSChildEmbedding LCFSEventIteration LCFSTermination

def withBirth (birth : unitInterval) (frame : Frame) : Frame := (birth, frame.2.1, frame.2.2)

/-- Only the bottom child frame carries a birth mark in the suspended
parent; every internal child's mark remains in its own parent's clock. -/
def rebase (birth : unitInterval) : List Frame → List Frame
  | [] => []
  | [frame] => [withBirth birth frame]
  | frame :: parent :: rest => frame :: rebase birth (parent :: rest)

def attach (birth : unitInterval) (tree : LCFSBusyTree.Tree) (parent : Frame) : Frame :=
  (parent.1, parent.2.1, (birth, tree) :: parent.2.2)

def embed (birth : unitInterval) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (origin : ℝ) (child : LCFSTreeParser.State) : LCFSTreeParser.State :=
  if child.2.1.length = 0 then
    (origin + child.1, attach birth (child.2.2[0]?.getD LCFSDecode.leaf) parent :: older, roots)
  else (origin + child.1, rebase birth child.2.1 ++ parent :: older, roots)

theorem arrive_rebase (birth : unitInterval) (parent : Frame) (older : List Frame)
    (frames : List Frame) (h : frames ≠ []) (elapsed : ℝ) :
    LCFSTreeParser.arrive elapsed (rebase birth frames ++ parent :: older) =
      rebase birth (LCFSTreeParser.arrive elapsed frames) ++ parent :: older := by
  cases frames with
  | nil => exact False.elim (h rfl)
  | cons frame frames =>
    cases frames with
    | nil => simp [rebase, arrive_parent, withBirth]
    | cons next frames => simp [rebase, arrive_parent]

/-- Until and including the child's return, parsing a shifted event in
the larger stack is exactly parsing it locally and embedding the result.
The completion branch attaches the whole built tree to the parent. -/
theorem consume_embed (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) (child : LCFSTreeParser.State)
    (event : LCFSTreeParser.Event) (hLive : child.2.1 ≠ []) :
    consume (shiftEvent origin event) (embed birth parent older roots origin child) =
      embed birth parent older roots origin (consume event child) := by
  rcases child with ⟨time, frames, finished⟩
  rcases event with ⟨epoch, arrival⟩
  have hLength : frames.length ≠ 0 := by simpa using hLive
  cases arrival with
  | true =>
    have hNewLength : (LCFSTreeParser.arrive (epoch - time) frames).length ≠ 0 := by
      rw [arrive_length]; omega
    simp only [consume, shiftEvent, ↓reduceIte, embed, hLength, hNewLength]
    rw [show origin + epoch - (origin + time) = epoch - time by ring,
      arrive_rebase birth parent older frames hLive]
  | false =>
    cases frames with
    | nil => exact False.elim (hLive rfl)
    | cons frame frames =>
      cases frames with
      | nil => simp [consume, shiftEvent, embed, rebase, close_child, close_root, attach, withBirth]
      | cons next frames =>
        cases frames with
        | nil => simp [consume, shiftEvent, embed, rebase, close_child, withBirth]
        | cons next' frames => simp [consume, shiftEvent, embed, rebase, close_child]

theorem embed_return (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) (child : LCFSTreeParser.State)
    (tree : LCFSBusyTree.Tree) (hFrames : child.2.1 = []) (hRoot : child.2.2 = [tree]) :
    embed birth parent older roots origin child =
      (origin + child.1, attach birth tree parent :: older, roots) := by
  simp [embed, hFrames, hRoot]

/-- A new child's initial root is precisely the parser state produced by
the global arrival, with the updated parent suspended beneath it. -/
theorem initial_lift (residuals : LCFSResidualStack.State) (origin previous : ℝ)
    (past : List (ℝ × Bool)) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (hPast : parse past = (previous, parent :: older, roots)) :
    LCFSTreeClock.ofHistory (liftHistory residuals origin past Queue.initial) =
      embed (clipMark (parent.2.1 + (origin - previous)))
        (parent.1, parent.2.1 + (origin - previous), parent.2.2) older roots origin
        (LCFSTreeClock.ofHistory Queue.initial) := by
  simp [LCFSTreeClock.ofHistory, liftHistory, Queue.initial, List.map_cons, shiftEvent,
    List.cons_append, parse, hPast, consume, embed, rebase, withBirth, fresh, empty, arrive]

theorem parser_next_lift (residuals : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (birth : unitInterval) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (sample : Raw) (hLive : ¬ done sample) (hFrames : (LCFSTreeClock.ofHistory sample.1.1).2.1 ≠ [])
    (hEmbed : LCFSTreeClock.ofHistory (liftHistory residuals origin past sample.1.1) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory sample.1.1)) :
    LCFSTreeClock.ofHistory (liftHistory residuals origin past (next sample).1.1) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory (next sample).1.1) := by
  classical
  by_cases ha : sample.2 < Queue.threshold sample.1.1
  · have hLift : LCFSTreeClock.ofHistory (liftHistory residuals origin past (next sample).1.1) =
        consume (shiftEvent origin (sample.1.1.2.1 + sample.2, true))
          (LCFSTreeClock.ofHistory (liftHistory residuals origin past sample.1.1)) := by
      simp only [next, hLive, ha, ↓reduceIte, eventMap, arrivalStep, swapLast, Function.comp_apply,
        Queue.arrive, liftHistory, LCFSTreeClock.ofHistory, List.map_cons, List.cons_append, parse, shiftEvent]
    rw [hLift, hEmbed, LCFSTreeClock.next_arrival sample hLive ha]
    exact consume_embed birth parent older roots origin _ _ hFrames
  · have hLift : LCFSTreeClock.ofHistory (liftHistory residuals origin past (next sample).1.1) =
        consume (shiftEvent origin (sample.1.1.2.1 + Queue.threshold sample.1.1, false))
          (LCFSTreeClock.ofHistory (liftHistory residuals origin past sample.1.1)) := by
      simp only [next, hLive, ha, ↓reduceIte, eventMap, Bool.false_eq_true, completeStep,
        Queue.complete, liftHistory, LCFSTreeClock.ofHistory, List.map_cons, List.cons_append, parse, shiftEvent]
    rw [hLift, hEmbed, LCFSTreeClock.next_completion sample hLive ha]
    exact consume_embed birth parent older roots origin _ _ hFrames

theorem parser_iterate_lift (residuals : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (birth : unitInterval) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (sample : Raw) (n : ℕ) (hLive : ∀ k < n, ¬ done ((next^[k]) sample))
    (hFrames : ∀ k < n, (LCFSTreeClock.ofHistory ((next^[k]) sample).1.1).2.1 ≠ [])
    (hSeed : LCFSTreeClock.ofHistory (liftHistory residuals origin past sample.1.1) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory sample.1.1)) :
    LCFSTreeClock.ofHistory (liftHistory residuals origin past ((next^[n]) sample).1.1) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory ((next^[n]) sample).1.1) := by
  induction n with
  | zero => exact hSeed
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact parser_next_lift residuals origin past birth parent older roots _ (hLive n (by omega))
      (hFrames n (by omega)) (ih (fun k hk => hLive k (by omega)) (fun k hk => hFrames k (by omega)))

theorem returned_parser_lift (residuals : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (birth : unitInterval) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n)
    (hSeed : LCFSTreeClock.ofHistory (liftHistory residuals origin past Queue.initial) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory Queue.initial)) :
    LCFSTreeClock.ofHistory (liftHistory residuals origin past (returned (sourceSample gaps)).1.1) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory (returned (sourceSample gaps)).1.1) := by
  obtain ⟨n, hn, _⟩ := source_busy_terminates gaps hExists
  have hLive := (returnIndex_spec ⟨n, hn⟩).2
  apply parser_iterate_lift residuals origin past birth parent older roots (sourceSample gaps) _ hLive _ hSeed
  intro k hk hNil
  have hMatch := (LCFSTreeClock.source_matches gaps hExists k).service
  have hLength := LCFSTreeClock.service_length _ _ hMatch
  rw [hNil] at hLength
  exact hLive k hk hLength.symm

/-- At the child's actual return the global parser has attached exactly
that child's complete source-driven tree. Parent service is unchanged,
and the elapsed global time is the child's complete unit-work count. -/
theorem returned_parser_attachment (residuals : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (birth : unitInterval) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n)
    (hSeed : LCFSTreeClock.ofHistory (liftHistory residuals origin past Queue.initial) =
      embed birth parent older roots origin (LCFSTreeClock.ofHistory Queue.initial)) :
    let tree := LCFSParsedTree.root (returned (sourceSample gaps)).1.1
    LCFSTreeClock.ofHistory (liftHistory residuals origin past (returned (sourceSample gaps)).1.1) =
      (origin + (LCFSBusyTree.count tree : ℝ), attach birth tree parent :: older, roots) := by
  let history := (returned (sourceSample gaps)).1.1
  let tree := LCFSParsedTree.root history
  have hEmpty := LCFSTreeClock.returned_source_frames_empty gaps hExists
  have hRoot := (LCFSParsedTree.returned_single_tree gaps hExists).1
  have hCount := (LCFSParsedTree.returned_single_tree gaps hExists).2
  change LCFSBusyTree.count tree = _ at hCount
  have hClock := (LCFSTreeClock.source_matches gaps hExists (returnIndex (sourceSample gaps))).clock
  change (LCFSTreeClock.ofHistory history).1 = history.2.1 at hClock
  have hTime := returned_source_time gaps hExists
  have hEnd : history.2.1 = (LCFSBusyTree.count tree : ℝ) := by
    rw [hTime, LCFSSourcePaths.departure, BilateralRenewal.anchor_zero, zero_add, hCount]
  change LCFSTreeClock.ofHistory (liftHistory residuals origin past history) = _
  rw [returned_parser_lift residuals origin past birth parent older roots gaps hExists hSeed,
    embed_return birth parent older roots origin _ tree hEmpty hRoot, hClock, hEnd]

/-- Concrete global child-return attachment, seeded from the actual
parser state before the child's arrival rather than an assumed law. -/
theorem embedded_child_tree_return (residuals : LCFSResidualStack.State) (origin previous : ℝ)
    (past : List (ℝ × Bool)) (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (hPast : parse past = (previous, parent :: older, roots)) (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    let birth := clipMark (parent.2.1 + (origin - previous))
    let suspended : Frame := (parent.1, parent.2.1 + (origin - previous), parent.2.2)
    let tree := LCFSParsedTree.root (returned (sourceSample gaps)).1.1
    LCFSTreeClock.ofHistory
      ((next^[returnIndex (sourceSample gaps)]) (liftRaw residuals origin past (sourceSample gaps))).1.1 =
      (origin + (LCFSBusyTree.count tree : ℝ), attach birth tree suspended :: older, roots) := by
  rw [returned_source_lift residuals origin past gaps hExists]
  exact returned_parser_attachment residuals origin past _ _ older roots gaps hExists
    (initial_lift residuals origin previous past parent older roots hPast)

end ButterflyQueues.LCFSChildTreeEmbedding
