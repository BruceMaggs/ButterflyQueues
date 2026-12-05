module
public import ButterflyQueues.LCFSPacketLifetime

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTreeParser
open LCFSBusyTree

instance : Inhabited unitInterval := ⟨0⟩

abbrev Children := List (unitInterval × Tree)
/-- Birth mark in the parent, elapsed own service, and completed children.
Children are stored in reverse completion order, with their marks attached. -/
abbrev Frame := unitInterval × (ℝ × Children)
abbrev State := ℝ × (List Frame × List Tree)
abbrev Event := ℝ × Bool

def nodeN (n : ℕ) (children : Children) : Tree :=
  .node n (fun i => (children[i.val]?.getD default).1)
    (fun i => (children[i.val]?.getD default).2)

def assemble (children : Children) : Tree := nodeN children.length children

theorem measurable_nodeN (n : ℕ) : Measurable (nodeN n) := by
  have hBirth : Measurable (fun children : Children => fun i : Fin n =>
      (children[i.val]?.getD default).1) :=
    measurable_pi_iff.mpr (fun i => (FiniteListSpace.measurable_getD i.val).fst)
  have hChild : Measurable (fun children : Children => fun i : Fin n =>
      (children[i.val]?.getD default).2) :=
    measurable_pi_iff.mpr (fun i => (FiniteListSpace.measurable_getD i.val).snd)
  exact (LCFSTreeMeasurable.measurable_node n).comp (hBirth.prodMk hChild)

theorem measurable_assemble : Measurable assemble :=
  FiniteListSpace.measurable_eval (fun children : Children => fun n => nodeN n children)
    measurable_nodeN List.length FiniteListSpace.measurable_length

def clipMark (work : ℝ) : unitInterval :=
  ⟨max 0 (min 1 work), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem measurable_clipMark : Measurable clipMark :=
  (measurable_const.max (measurable_const.min measurable_id)).subtype_mk

theorem clipMark_eq (service : ℝ) (h : service ∈ Set.Icc (0 : ℝ) 1) :
    (clipMark service : ℝ) = service := by
  simp [clipMark, min_eq_right h.2, max_eq_right h.1]

def fresh (birth : unitInterval) : Frame := (birth, 0, [])

def arrive (elapsed : ℝ) (frames : List Frame) : List Frame :=
  if frames.length = 0 then [fresh 0]
  else
    let parent := frames[0]?.getD default
    let work := parent.2.1 + elapsed
    fresh (clipMark work) :: (parent.1, work, parent.2.2) :: frames.drop 1

/-- Closing a child attaches its full tree to the parent's saved birth
mark. The parent's own-service clock is left exactly unchanged. -/
def close (frames : List Frame) (roots : List Tree) : List Frame × List Tree :=
  if frames.length = 0 then (frames, roots)
  else
    let child := frames[0]?.getD default
    let tree := assemble child.2.2
    let rest := frames.drop 1
    if rest.length = 0 then ([], tree :: roots)
    else
      let parent := rest[0]?.getD default
      ((parent.1, parent.2.1, (child.1, tree) :: parent.2.2) :: rest.drop 1, roots)

def consume (event : Event) (state : State) : State :=
  if event.2 then (event.1, arrive (event.1 - state.1) state.2.1, state.2.2)
  else (event.1, close state.2.1 state.2.2)

def empty : State := (0, [], [])

def parse : List Event → State
  | [] => empty
  | event :: events => consume event (parse events)

theorem arrive_parent (elapsed : ℝ) (parent : Frame) (rest : List Frame) :
    arrive elapsed (parent :: rest) =
      fresh (clipMark (parent.2.1 + elapsed)) ::
        (parent.1, parent.2.1 + elapsed, parent.2.2) :: rest := by
  simp [arrive]

theorem close_child (child parent : Frame) (rest : List Frame) (roots : List Tree) :
    close (child :: parent :: rest) roots =
      ((parent.1, parent.2.1, (child.1, assemble child.2.2) :: parent.2.2) :: rest, roots) := by
  simp [close]

theorem close_root (root : Frame) (roots : List Tree) :
    close [root] roots = ([], assemble root.2.2 :: roots) := by
  simp [close]

theorem arrive_length (elapsed : ℝ) (frames : List Frame) :
    (arrive elapsed frames).length = frames.length + 1 := by
  cases frames <;> simp [arrive]

theorem close_length (frames : List Frame) (roots : List Tree) :
    (close frames roots).1.length = frames.length - 1 := by
  cases frames with
  | nil => rfl
  | cons child rest => cases rest <;> simp [close]

theorem measurable_arrive : Measurable (fun pair : ℝ × List Frame => arrive pair.1 pair.2) := by
  have hHead := (FiniteListSpace.measurable_getD 0).comp (measurable_snd : Measurable (Prod.snd : ℝ × List Frame → List Frame))
  have hWork := hHead.snd.fst.add measurable_fst
  have hChild : Measurable (fun pair : ℝ × List Frame => fresh (clipMark ((pair.2[0]?.getD default).2.1 + pair.1))) :=
    (measurable_clipMark.comp hWork).prodMk (measurable_const.prodMk measurable_const)
  have hParent := hHead.fst.prodMk (hWork.prodMk hHead.snd.snd)
  have hRest := (FiniteListSpace.measurable_drop 1).comp (measurable_snd : Measurable (Prod.snd : ℝ × List Frame → List Frame))
  exact Measurable.ite (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_snd) measurable_const)
    measurable_const (FiniteListSpace.measurable_cons.comp
      (hChild.prodMk (FiniteListSpace.measurable_cons.comp (hParent.prodMk hRest))))

theorem measurable_close : Measurable (fun pair : List Frame × List Tree => close pair.1 pair.2) := by
  have hChild := (FiniteListSpace.measurable_getD 0).comp (measurable_fst : Measurable (Prod.fst : List Frame × List Tree → List Frame))
  have hTree := measurable_assemble.comp hChild.snd.snd
  have hRest := (FiniteListSpace.measurable_drop 1).comp (measurable_fst : Measurable (Prod.fst : List Frame × List Tree → List Frame))
  have hParent := (FiniteListSpace.measurable_getD 0).comp hRest
  have hChildren := FiniteListSpace.measurable_cons.comp ((hChild.fst.prodMk hTree).prodMk hParent.snd.snd)
  have hFrame := hParent.fst.prodMk (hParent.snd.fst.prodMk hChildren)
  exact Measurable.ite (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_fst) measurable_const)
    measurable_id (Measurable.ite (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp hRest) measurable_const)
      (measurable_const.prodMk (FiniteListSpace.measurable_cons.comp (hTree.prodMk measurable_snd)))
      ((FiniteListSpace.measurable_cons.comp (hFrame.prodMk ((FiniteListSpace.measurable_drop 1).comp hRest))).prodMk measurable_snd))

theorem measurable_consume : Measurable (fun pair : Event × State => consume pair.1 pair.2) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const)
    (measurable_fst.fst.prodMk
      ((measurable_arrive.comp ((measurable_fst.fst.sub measurable_snd.fst).prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd))
    (measurable_fst.fst.prodMk (measurable_close.comp (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))

def parseSteps : ℕ → List Event → State
  | 0, _ => empty
  | n + 1, events => if events.length = 0 then empty
      else consume (events[0]?.getD (0, false)) (parseSteps n (events.drop 1))

theorem parseSteps_eq (n : ℕ) (events : List Event) (hn : events.length ≤ n) :
    parseSteps n events = parse events := by
  induction n generalizing events with
  | zero => have he : events = [] := List.length_eq_zero_iff.mp (by omega); subst events; rfl
  | succ n ih =>
    cases events with
    | nil => rfl
    | cons event events =>
      simp only [parseSteps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
        List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero, parse]
      rw [ih events (by simpa using Nat.le_of_succ_le_succ hn)]

theorem measurable_parseSteps (n : ℕ) : Measurable (parseSteps n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (measurableSet_eq_fun FiniteListSpace.measurable_length measurable_const)
      measurable_const (measurable_consume.comp ((FiniteListSpace.measurable_getD 0).prodMk
        (ih.comp (FiniteListSpace.measurable_drop 1))))

theorem measurable_parse : Measurable parse := by
  have h := FiniteListSpace.measurable_eval
    (fun events : List Event => fun n => parseSteps n events) measurable_parseSteps
    List.length FiniteListSpace.measurable_length
  convert h using 1
  funext events
  exact (parseSteps_eq _ events le_rfl).symm

end ButterflyQueues.LCFSTreeParser
