module
public import ButterflyQueues.LCFSBusyTree
public import ButterflyQueues.LCFSOffspring

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped BigOperators

namespace ButterflyQueues.LCFSDecode
open LCFSBusyTree

def leaf : Tree := .node 0 Fin.elim0 Fin.elim0

theorem reverse_leaf : reverse leaf = leaf := by
  unfold leaf reverse
  congr 1 <;> funext i <;> exact Fin.elim0 i

theorem regular_leaf : Regular leaf := by
  exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

def push (arity : ℕ) (birth : ℕ → unitInterval) (stack : List Tree) : List Tree :=
  .node arity (fun i => birth i.val) (fun i => stack[i.val]?.getD leaf) :: stack.drop arity

def decodeList (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval) : List ℕ → List Tree
  | [] => []
  | i :: rest => push (offspring i) (marks i) (decodeList offspring marks rest)

def decode (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval) (length : ℕ) : List Tree :=
  decodeList offspring marks (List.range length)

def tree (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval) (length : ℕ) : Tree :=
  (decode offspring marks length).headD leaf

def reflectMarks (marks : ℕ → ℕ → unitInterval) : ℕ → ℕ → unitInterval :=
  fun i j => unitInterval.symm (marks i j)

theorem reverse_getD (stack : List Tree) (i : ℕ) :
    ((stack.map reverse)[i]?.getD leaf) = reverse (stack[i]?.getD leaf) := by
  induction stack generalizing i with
  | nil => exact reverse_leaf.symm
  | cons head tail ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem push_reflection (arity : ℕ) (birth : ℕ → unitInterval) (stack : List Tree) :
    push arity (fun i => unitInterval.symm (birth i)) (stack.map reverse) =
      (push arity birth stack).map reverse := by
  simp only [push, List.map_cons, reverse, List.map_drop]
  congr 2
  funext i
  exact reverse_getD stack i.val

theorem decodeList_reflection (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval) (indices : List ℕ) :
    decodeList offspring (reflectMarks marks) indices = (decodeList offspring marks indices).map reverse := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
      simp only [decodeList, ih]
      exact push_reflection _ _ _

theorem tree_reflection (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval) (length : ℕ) :
    tree offspring (reflectMarks marks) length = reverse (tree offspring marks length) := by
  unfold tree decode
  rw [decodeList_reflection]
  cases decodeList offspring marks (List.range length) with
  | nil => exact reverse_leaf.symm
  | cons _ _ => rfl

theorem regular_getD (stack : List Tree) (h : ∀ x ∈ stack, Regular x) (i : ℕ) :
    Regular (stack[i]?.getD leaf) := by
  induction stack generalizing i with
  | nil => exact regular_leaf
  | cons head tail ih =>
      cases i with
      | zero => exact h head (by simp)
      | succ i => exact ih (fun x hx => h x (by simp [hx])) i

theorem decodeList_regular (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval)
    (hMarks : ∀ i, Function.Injective (marks i)) (indices : List ℕ) :
    ∀ x ∈ decodeList offspring marks indices, Regular x := by
  induction indices with
  | nil => simp only [decodeList, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons i rest ih =>
      intro x hx
      rcases List.mem_cons.mp hx with hHead | hTail
      · subst x
        exact ⟨(hMarks i).comp Fin.val_injective, fun j => regular_getD _ ih j.val⟩
      · exact ih x (List.mem_of_mem_drop hTail)

theorem tree_regular (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval)
    (hMarks : ∀ i, Function.Injective (marks i)) (length : ℕ) : Regular (tree offspring marks length) := by
  have h := decodeList_regular offspring marks hMarks (List.range length)
  unfold tree decode
  cases hl : decodeList offspring marks (List.range length) with
  | nil => exact regular_leaf
  | cons x xs => exact h x (by rw [hl]; simp)

def totalCount (stack : List Tree) : ℕ := (stack.map count).sum

theorem sum_getD (stack : List Tree) (arity : ℕ) (h : arity ≤ stack.length) :
    (∑ i : Fin arity, count (stack[i.val]?.getD leaf)) = ((stack.take arity).map count).sum := by
  induction arity generalizing stack with
  | zero => simp
  | succ arity ih =>
      cases stack with
      | nil => simp at h
      | cons head tail =>
          rw [Fin.sum_univ_succ]
          simpa only [List.getElem?_cons_zero, Option.getD_some, Fin.val_zero,
            Fin.val_succ, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] using
            congrArg (fun n => count head + n) (ih tail (by simpa using Nat.le_of_succ_le_succ h))

theorem totalCount_push (arity : ℕ) (birth : ℕ → unitInterval) (stack : List Tree)
    (h : arity ≤ stack.length) : totalCount (push arity birth stack) = 1 + totalCount stack := by
  have hSplit := List.sum_take_add_sum_drop (stack.map count) arity
  rw [← List.map_take, ← List.map_drop] at hSplit
  simp only [push, totalCount, List.map_cons, List.sum_cons, count]
  rw [sum_getD stack arity h]
  omega

theorem decode_suffix (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval) (first length : ℕ)
    (hEnd : LCFSOffspring.pending offspring (first + length) = 0)
    (hBefore : ∀ i, first ≤ i → i < first + length → 0 < LCFSOffspring.pending offspring i) :
    (decodeList offspring marks (List.range' first length)).length =
        (LCFSOffspring.pending offspring first).toNat ∧
      totalCount (decodeList offspring marks (List.range' first length)) = length := by
  induction length generalizing first with
  | zero =>
      simp only [Nat.add_zero] at hEnd
      simp [decodeList, totalCount, hEnd]
  | succ length ih =>
      have hIH := ih (first + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 length] using hEnd)
        (fun i hlo hhi => hBefore i (by omega) (by omega))
      have hPos := hBefore first le_rfl (by omega)
      have hStep := LCFSOffspring.pending_succ offspring first
      have hSize : offspring first ≤ (decodeList offspring marks (List.range' (first + 1) length)).length := by
        rw [hIH.1]
        omega
      rw [List.range'_succ, decodeList]
      constructor
      · simp only [push, List.length_cons, List.length_drop]
        rw [hIH.1]
        omega
      · rw [totalCount_push _ _ _ hSize, hIH.2]
        omega

theorem tree_count (offspring : ℕ → ℕ) (marks : ℕ → ℕ → unitInterval)
    (h : LCFSOffspring.Finite offspring) :
    count (tree offspring marks (LCFSOffspring.stop offspring)) = LCFSOffspring.stop offspring := by
  obtain ⟨hPos, hEnd, hBefore⟩ := LCFSOffspring.stop_spec offspring h
  have hDecode := decode_suffix offspring marks 0 (LCFSOffspring.stop offspring)
    (by simpa only [Nat.zero_add] using hEnd) (fun i _ hi => hBefore i (by simpa using hi))
  simp only [LCFSOffspring.pending_zero, Int.toNat_one] at hDecode
  have hRange : List.range' 0 (LCFSOffspring.stop offspring) = List.range (LCFSOffspring.stop offspring) := List.range_eq_range'.symm
  rw [hRange] at hDecode
  unfold tree decode
  cases hl : decodeList offspring marks (List.range (LCFSOffspring.stop offspring)) with
  | nil => simp only [hl, List.length_nil] at hDecode; omega
  | cons head tail =>
      have hTail : tail = [] := List.length_eq_zero_iff.mp (by
        have hLength := hDecode.1
        simp only [hl, List.length_cons] at hLength
        omega)
      subst tail
      simpa only [hl, totalCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.headD_cons, Nat.add_zero] using hDecode.2

end ButterflyQueues.LCFSDecode
