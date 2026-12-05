module
public import ButterflyQueues.LCFSOwnService
public import ButterflyQueues.LCFSChildRelabel
public import ButterflyQueues.PoissonPatternRemoval

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSAssemblyPermutation
open LCFSTreeParser

theorem perm_indexEquiv {E : Type*} {left right : List E} (h : left.Perm right) :
    ∃ e : Fin left.length ≃ Fin right.length, ∀ i, left.get i = right.get (e i) := by
  classical
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a left right h ih =>
    obtain ⟨e, he⟩ := ih
    let lifted := (finSuccEquiv left.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv right.length).symm)
    refine ⟨lifted, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [lifted]
    · simpa [lifted] using he j
  | swap a b list =>
    let e : Equiv.Perm (Fin (list.length + 2)) := Equiv.swap 0 1
    refine ⟨e, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [e]
    · simp [e]
    · have h0 : k.succ.succ ≠ (0 : Fin (list.length + 2)) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have h1 : k.succ.succ ≠ (1 : Fin (list.length + 2)) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      simp only [e]
      rfl
  | trans hLeft hRight ihLeft ihRight =>
    obtain ⟨e, he⟩ := ihLeft
    obtain ⟨f, hf⟩ := ihRight
    exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

theorem node_equiv {n m : ℕ} (e : Fin n ≃ Fin m)
    (birth : Fin m → unitInterval) (child : Fin m → LCFSBusyTree.Tree) :
    LCFSBusyTree.count (.node n (fun i => birth (e i)) (fun i => child (e i))) =
        LCFSBusyTree.count (.node m birth child) ∧
      List.Perm (LCFSBusyTree.packets (.node n (fun i => birth (e i)) (fun i => child (e i))))
        (LCFSBusyTree.packets (.node m birth child)) := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst m
  exact ⟨LCFSChildRelabel.count_reindex birth child e, LCFSChildRelabel.packets_perm birth child e⟩

theorem assemble_eq_get (children : Children) :
    assemble children = LCFSBusyTree.Tree.node children.length
      (fun i => (children.get i).1) (fun i => (children.get i).2) := by
  unfold assemble nodeN
  congr 1 <;> funext i <;>
    simp only [List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]

/-- Permuting direct children preserves both total work and complete
packet records, including arrival/departure times and service paths. -/
theorem assemble_relabel {left right : Children} (h : left.Perm right) :
    LCFSBusyTree.count (assemble left) = LCFSBusyTree.count (assemble right) ∧
      List.Perm (LCFSBusyTree.packets (assemble left)) (LCFSBusyTree.packets (assemble right)) := by
  obtain ⟨e, he⟩ := perm_indexEquiv h
  have hNode : assemble left = LCFSBusyTree.Tree.node left.length
      (fun i => (right.get (e i)).1) (fun i => (right.get (e i)).2) := by
    rw [assemble_eq_get]
    congr 1 <;> funext i <;> rw [he i]
  rw [hNode, assemble_eq_get right]
  exact node_equiv e (fun i => (right.get i).1) (fun i => (right.get i).2)

theorem assemble_points_perm {left right : Children} (h : left.Perm right) :
    List.Perm (LCFSTreeMeasurable.points (assemble left))
      (LCFSTreeMeasurable.points (assemble right)) :=
  (assemble_relabel h).2.map (fun packet : LCFSBusyTree.Packet => (packet.arrival, packet.departure))

theorem assemble_marked_measure {left right : Children} (h : left.Perm right) :
    FiniteCounting.counting (LCFSTreeMeasurable.points (assemble left)) =
      FiniteCounting.counting (LCFSTreeMeasurable.points (assemble right)) :=
  LCFSChildRelabel.counting_perm (assemble_points_perm h)

abbrev Trace := ℕ × Measure (ℝ × ℝ)

def trace (tree : LCFSBusyTree.Tree) : Trace :=
  (LCFSBusyTree.count tree, FiniteCounting.counting (LCFSTreeMeasurable.points tree))

theorem measurable_trace : Measurable trace :=
  LCFSTreeMeasurable.measurable_count.prodMk
    (FiniteCounting.measurable_counting.comp LCFSTreeMeasurable.measurable_points)

theorem trace_assemble_perm {left right : Children} (h : left.Perm right) :
    trace (assemble left) = trace (assemble right) :=
  Prod.ext (assemble_relabel h).1 (assemble_marked_measure h)

def observable (F : Trace → ℝ≥0∞) (saved : Children) (children : Children) : ℝ≥0∞ :=
  F (trace (assemble (children ++ saved)))

theorem observable_symmetric (F : Trace → ℝ≥0∞) (saved : Children)
    (left right : Children) (h : left.Perm right) :
    observable F saved left = observable F saved right :=
  congrArg F (trace_assemble_perm (h.append_right saved))

theorem measurable_observable {F : Trace → ℝ≥0∞} (hF : Measurable F) (saved : Children) :
    Measurable (observable F saved) :=
  hF.comp (measurable_trace.comp
    (measurable_assemble.comp (FiniteListSpace.measurable_append.comp
      (measurable_id.prodMk measurable_const))))

theorem observable_cons_move (F : Trace → ℝ≥0∞) (saved : Children)
    (x : unitInterval × LCFSBusyTree.Tree) (rest : Children) :
    observable F saved (x :: rest) = observable F (x :: saved) rest :=
  congrArg F (trace_assemble_perm List.perm_middle.symm)

def patternIntegral (rate : ℝ≥0) (ν : Measure LCFSBusyTree.Tree) (a : unitInterval)
    (saved : Children) (n : ℕ) (F : Trace → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ children, PoissonPatternRemoval.countTest n (observable F saved) children
    ∂PoissonPattern.law rate (PoissonPayloadRemaining.remaining a ν)

theorem patternIntegral_zero (rate : ℝ≥0) (ν : Measure LCFSBusyTree.Tree) [IsProbabilityMeasure ν]
    (a : unitInterval) (ha : a < 1) (saved : Children)
    (F : Trace → ℝ≥0∞) (hF : Measurable F) :
    patternIntegral rate ν a saved 0 F =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F (trace (assemble saved)) := by
  exact PoissonPatternRemoval.pattern_count_zero rate a ha ν (observable F saved)
    (measurable_observable hF saved) (observable_symmetric F saved)

/-- Whole-pattern trace recurrence in exactly the root queue's own-service
coordinates. The saved children grow in reverse chronological order. -/
theorem patternIntegral_succ {rate : ℝ≥0} (hr : 0 < rate)
    (ν : Measure LCFSBusyTree.Tree) [IsProbabilityMeasure ν]
    (a : unitInterval) (ha : a < 1) (saved : Children) (n : ℕ)
    (F : Trace → ℝ≥0∞) (hF : Measurable F) :
    patternIntegral rate ν a saved (n + 1) F =
      ∫⁻ gap, ∫⁻ child, patternIntegral rate ν (LCFSArrivalClock.mark a gap)
        ((LCFSArrivalClock.mark a gap, child) :: saved) n F ∂ν
          ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ))) := by
  rw [patternIntegral, PoissonPatternRemoval.pattern_count_succ_source hr a ha ν
    (observable F saved) (measurable_observable hF saved) (observable_symmetric F saved) n]
  apply lintegral_congr
  intro gap
  unfold LCFSPayloadServiceKernel.payloadIntegral
  apply lintegral_congr
  intro child
  unfold PoissonPayloadKernel.resumeIntegral patternIntegral
  apply lintegral_congr
  intro rest
  unfold PoissonPatternRemoval.countTest
  by_cases hn : rest.length = n
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hn, ↓reduceIte]
    exact observable_cons_move F saved _ rest
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hn, ↓reduceIte]

end ButterflyQueues.LCFSAssemblyPermutation
