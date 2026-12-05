module
public import ButterflyQueues.LCFSChronologicalRestart
public import ButterflyQueues.LCFSChildPlacement

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParserLayout
open LCFSTreeParser LCFSChildPlacement

def Link (child parent : Frame) : Prop :=
  (child.1 : ℝ) = parent.2.1 ∧ ∀ item ∈ parent.2.2, (item.1 : ℝ) < (child.1 : ℝ)

def Boundary (birth : unitInterval) (start : ℝ) (frames : List Frame)
    (pending : List LCFSPacketParser.Pending) (inner : Prop) : Prop :=
  match frames, pending with
  | [], [] => start = 0
  | parent :: _, _ :: _ => Link (fresh birth) parent ∧ inner
  | _, _ => False

/-- Each frame's completed children fit before its own-service clock.
The recursive clock for a suspended parent is its active child's actual
birth epoch; adjacent frames retain the precise suspension mark. -/
def Layout (time : ℝ) : List Frame → List LCFSPacketParser.Pending → Prop
  | [], [] => True
  | frame :: frames, packet :: pending =>
      time = packet.2 + frame.2.1 + work frame.2.2 ∧
      (∀ item ∈ frame.2.2, (item.1 : ℝ) ≤ frame.2.1) ∧
      Boundary frame.1 packet.2 frames pending (Layout packet.2 frames pending)
  | _, _ => False

theorem advance_top (time gap : ℝ) (frame : Frame) (frames : List Frame)
    (packet : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending)
    (h : Layout time (frame :: frames) (packet :: pending)) (hg : 0 ≤ gap) :
    Layout (time + gap) ((frame.1, frame.2.1 + gap, frame.2.2) :: frames) (packet :: pending) := by
  refine ⟨?_, ?_, h.2.2⟩
  · have ht := h.1
    change time + gap = packet.2 + (frame.2.1 + gap) + work frame.2.2
    linarith
  · intro item hi
    have hb := h.2.1 item hi
    change (item.1 : ℝ) ≤ frame.2.1 + gap
    linarith

theorem arrival (time gap : ℝ) (frame : Frame) (frames : List Frame)
    (packet : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending) (id : ℕ)
    (h : Layout time (frame :: frames) (packet :: pending)) (hg : 0 < gap)
    (hMark : (clipMark (frame.2.1 + gap) : ℝ) = frame.2.1 + gap) :
    Layout (time + gap) (LCFSTreeParser.arrive gap (frame :: frames))
      ((id, time + gap) :: packet :: pending) := by
  rw [arrive_parent]
  refine ⟨?_, ?_, ?_, advance_top time gap frame frames packet pending h hg.le⟩
  · change time + gap = time + gap + 0 + work []
    simp [work_nil]
  · intro item hi
    exact (List.not_mem_nil hi).elim
  · constructor
    · exact hMark
    · intro item hi
      have hb := h.2.1 item hi
      change (item.1 : ℝ) < (clipMark (frame.2.1 + gap) : ℝ)
      rw [hMark]
      linarith

theorem completion_end (time residual : ℝ) (child : Frame) (frames : List Frame)
    (packet : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending)
    (h : Layout time (child :: frames) (packet :: pending))
    (hr : residual = 1 - child.2.1) :
    time + residual = packet.2 + (LCFSBusyTree.count (assemble child.2.2) : ℝ) := by
  rw [count_assemble]
  have ht := h.1
  linarith

theorem completion_child (time residual : ℝ) (child parent : Frame) (frames : List Frame)
    (packet p : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending)
    (h : Layout time (child :: parent :: frames) (packet :: p :: pending))
    (hr : residual = 1 - child.2.1) :
    Layout (time + residual)
      ((parent.1, parent.2.1, (child.1, assemble child.2.2) :: parent.2.2) :: frames) (p :: pending) := by
  have hEnd := completion_end time residual child (parent :: frames) packet (p :: pending) h hr
  have hLink := h.2.2.1
  have hParent := h.2.2.2
  refine ⟨?_, ?_, hParent.2.2⟩
  · change time + residual = p.2 + parent.2.1 + work ((child.1, assemble child.2.2) :: parent.2.2)
    rw [work_cons]
    have ht := hParent.1
    linarith
  · intro item hi
    rcases List.mem_cons.mp hi with he | he
    · subst item
      exact hLink.1.le
    · exact hParent.2.1 item he

theorem completion_root (time residual : ℝ) (child : Frame) (packet : LCFSPacketParser.Pending)
    (h : Layout time [child] [packet]) (hr : residual = 1 - child.2.1) :
    packet.2 = 0 ∧ time + residual = (LCFSBusyTree.count (assemble child.2.2) : ℝ) := by
  have hEnd := completion_end time residual child [] packet [] h hr
  exact ⟨h.2.2, by rw [h.2.2, zero_add] at hEnd; exact hEnd⟩

def forest : List Frame → List LCFSPacketParser.Pending → Measure LCFSTraceTransform.Point
  | frame :: frames, packet :: pending => descendants packet.2 frame.2.2 + forest frames pending
  | _, _ => 0

def rootsMeasure (roots : List LCFSBusyTree.Tree) : Measure LCFSTraceTransform.Point :=
  (roots.map (fun tree => (LCFSAssemblyPermutation.trace tree).2)).sum

def recorded (state : LCFSPacketParser.State) : Measure LCFSTraceTransform.Point :=
  FiniteCounting.counting (state.2.2.map Prod.snd)

theorem forest_arrival (gap : ℝ) (frame : Frame) (frames : List Frame)
    (packet : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending) (id : ℕ) (time : ℝ) :
    forest (LCFSTreeParser.arrive gap (frame :: frames)) ((id, time) :: packet :: pending) =
      forest (frame :: frames) (packet :: pending) := by
  rw [arrive_parent]
  simp only [forest, fresh, descendants_nil, zero_add]

theorem forest_completion_child (time residual : ℝ) (child parent : Frame) (frames : List Frame)
    (packet p : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending)
    (h : Layout time (child :: parent :: frames) (packet :: p :: pending))
    (hr : residual = 1 - child.2.1) :
    forest ((parent.1, parent.2.1, (child.1, assemble child.2.2) :: parent.2.2) :: frames) (p :: pending) =
      Measure.dirac (packet.2, time + residual) + forest (child :: parent :: frames) (packet :: p :: pending) := by
  have hEnd := completion_end time residual child (parent :: frames) packet (p :: pending) h hr
  have hLink := h.2.2.1
  have hParent := h.2.2.2
  have hBirth : (child.1 : ℝ) = parent.2.1 := hLink.1
  have hEarlier : ∀ item ∈ parent.2.2, (item.1 : ℝ) < (child.1 : ℝ) := hLink.2
  have hStart : p.2 + (child.1 : ℝ) + work parent.2.2 = packet.2 := by
    rw [hBirth]
    exact hParent.1.symm
  simp only [forest]
  rw [descendants_cons _ _ _ _ hEarlier, hStart, shifted_tree, ← hEnd]
  ac_rfl

structure Paired (tree : LCFSTreeParser.State) (packets : LCFSPacketParser.State) : Prop where
  layout : Layout tree.1 tree.2.1 packets.2.1
  records : recorded packets = forest tree.2.1 packets.2.1 + rootsMeasure tree.2.2

theorem paired_arrival (time : ℝ) (frame : Frame) (frames : List Frame) (roots : List LCFSBusyTree.Tree)
    (n : ℕ) (packet : LCFSPacketParser.Pending) (pending : List LCFSPacketParser.Pending)
    (completed : List LCFSPacketParser.Packet)
    (h : Paired (time, frame :: frames, roots) (n, packet :: pending, completed))
    (gap : ℝ) (hg : 0 < gap) (hMark : (clipMark (frame.2.1 + gap) : ℝ) = frame.2.1 + gap) :
    Paired (LCFSTreeParser.consume (time + gap, true) (time, frame :: frames, roots))
      (LCFSPacketParser.consume (time + gap, true) (n, packet :: pending, completed)) := by
  constructor
  · simp only [LCFSTreeParser.consume, LCFSPacketParser.consume, ↓reduceIte, add_sub_cancel_left]
    exact arrival time gap frame frames packet pending n h.layout hg hMark
  · change recorded (n + 1, (n, time + gap) :: packet :: pending, completed) = _
    change recorded (n, packet :: pending, completed) =
      forest (LCFSTreeParser.arrive (time + gap - time) (frame :: frames))
        ((n, time + gap) :: packet :: pending) + rootsMeasure roots
    rw [add_sub_cancel_left, forest_arrival]
    exact h.records

theorem paired_completion_child (time : ℝ) (child parent : Frame) (frames : List Frame)
    (roots : List LCFSBusyTree.Tree) (n : ℕ) (packet p : LCFSPacketParser.Pending)
    (pending : List LCFSPacketParser.Pending) (completed : List LCFSPacketParser.Packet)
    (h : Paired (time, child :: parent :: frames, roots) (n, packet :: p :: pending, completed))
    (residual : ℝ) (hr : residual = 1 - child.2.1) :
    Paired (LCFSTreeParser.consume (time + residual, false) (time, child :: parent :: frames, roots))
      (LCFSPacketParser.consume (time + residual, false) (n, packet :: p :: pending, completed)) := by
  rw [LCFSPacketParser.consume_completion]
  constructor
  · change Layout (time + residual) (close (child :: parent :: frames) roots).1 (p :: pending)
    rw [close_child]
    exact completion_child time residual child parent frames packet p pending h.layout hr
  · change recorded (n, p :: pending, (packet.1, packet.2, time + residual) :: completed) = _
    simp only [recorded, List.map_cons, LCFSChildRelabel.counting_cons]
    change Measure.dirac (packet.2, time + residual) + recorded (n, packet :: p :: pending, completed) =
      forest (close (child :: parent :: frames) roots).1 (p :: pending) + rootsMeasure (close (child :: parent :: frames) roots).2
    rw [close_child, forest_completion_child time residual child parent frames packet p pending h.layout hr,
      h.records, add_assoc]

theorem paired_completion_root (time : ℝ) (child : Frame) (roots : List LCFSBusyTree.Tree)
    (n : ℕ) (packet : LCFSPacketParser.Pending) (completed : List LCFSPacketParser.Packet)
    (h : Paired (time, [child], roots) (n, [packet], completed))
    (residual : ℝ) (hr : residual = 1 - child.2.1) :
    Paired (LCFSTreeParser.consume (time + residual, false) (time, [child], roots))
      (LCFSPacketParser.consume (time + residual, false) (n, [packet], completed)) := by
  rw [LCFSPacketParser.consume_completion]
  constructor
  · change Layout (time + residual) (close [child] roots).1 []
    rw [close_root]
    trivial
  · have hRoot := completion_root time residual child packet h.layout hr
    change recorded (n, [], (packet.1, packet.2, time + residual) :: completed) = _
    simp only [recorded, List.map_cons, LCFSChildRelabel.counting_cons]
    change Measure.dirac (packet.2, time + residual) + recorded (n, [packet], completed) =
      forest (close [child] roots).1 [] + rootsMeasure (close [child] roots).2
    rw [close_root, h.records]
    simp only [forest, rootsMeasure, List.map_cons, List.sum_cons, add_zero, zero_add]
    rw [hRoot.1, hRoot.2, trace_assemble_measure]
    ac_rfl

end ButterflyQueues.LCFSParserLayout
