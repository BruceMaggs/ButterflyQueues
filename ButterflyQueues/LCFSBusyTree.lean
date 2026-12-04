module
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Data.Finset.Order

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace ButterflyQueues.LCFSBusyTree

/-- A job and the jobs that interrupt its own unit of service. Children
are indexed independently of their chronological order. -/
inductive Tree where
  | node (arity : ℕ) (birth : Fin arity → unitInterval) (child : Fin arity → Tree) : Tree

def count : Tree → ℕ
  | .node n _ child => 1 + ∑ i : Fin n, count (child i)

def reverse : Tree → Tree
  | .node n birth child => .node n (fun i => unitInterval.symm (birth i)) (fun i => reverse (child i))

def Regular : Tree → Prop
  | .node _ birth child => Function.Injective birth ∧ ∀ i, Regular (child i)

theorem reverse_reverse (tree : Tree) : reverse (reverse tree) = tree := by
  induction tree with
  | node n birth child ih =>
      simp only [reverse, unitInterval.symm_symm, ih]

theorem count_reverse (tree : Tree) : count (reverse tree) = count tree := by
  induction tree with
  | node n birth child ih => simp only [reverse, count, ih]

theorem count_positive (tree : Tree) : 0 < count tree := by
  cases tree
  simp only [count]
  omega

theorem regular_reverse (tree : Tree) (h : Regular tree) : Regular (reverse tree) := by
  induction tree with
  | node n birth child ih =>
      refine ⟨?_, fun i => ih i (h.2 i)⟩
      exact (show Function.Involutive unitInterval.symm from unitInterval.symm_symm).injective.comp h.1

noncomputable def position {n : ℕ} (birth : Fin n → ℝ) (work : Fin n → ℝ) (i : Fin n) : ℝ :=
  birth i + ∑ j : Fin n, if birth j < birth i then work j else 0

theorem position_reversal {n : ℕ} (birth : Fin n → ℝ) (work : Fin n → ℝ)
    (hBirth : Function.Injective birth) (i : Fin n) :
    position (fun j => 1 - birth j) work i =
      (1 + ∑ j, work j) - position birth work i - work i := by
  classical
  have hTerm (j : Fin n) :
      (if birth j < birth i then work j else 0) +
      (if birth i < birth j then work j else 0) + (if j = i then work j else 0) = work j := by
    by_cases hEq : j = i
    · subst j
      simp
    · have hNe : birth j ≠ birth i := fun h => hEq (hBirth h)
      rcases lt_or_gt_of_ne hNe with hlt | hgt
      · simp [hEq, hlt, not_lt_of_ge hlt.le]
      · simp [hEq, hgt, not_lt_of_ge hgt.le]
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun j _ => hTerm j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSum
  simp only [position, sub_lt_sub_iff_left]
  linarith

noncomputable def arrivals : Tree → Measure ℝ
  | .node n birth child => Measure.dirac 0 + ∑ i : Fin n,
      (arrivals (child i)).map (fun t => t + position (fun j => (birth j : ℝ))
        (fun j => (count (child j) : ℝ)) i)

noncomputable def departures : Tree → Measure ℝ
  | .node n birth child => Measure.dirac (count (.node n birth child) : ℝ) + ∑ i : Fin n,
      (departures (child i)).map (fun t => t + position (fun j => (birth j : ℝ))
        (fun j => (count (child j) : ℝ)) i)

noncomputable def mirror (length : ℝ) (events : Measure ℝ) : Measure ℝ :=
  events.map (fun t => length - t)

theorem mirror_shift (events : Measure ℝ) (length childLength start finish : ℝ)
    (h : finish = length - start - childLength) :
    (mirror childLength events).map (fun t => t + finish) =
      mirror length (events.map (fun t => t + start)) := by
  have hAdd (s : ℝ) : Measurable (fun t : ℝ => t + s) := measurable_id.add_const s
  have hSub (s : ℝ) : Measurable (fun t : ℝ => s - t) := measurable_const.sub measurable_id
  rw [mirror, mirror, Measure.map_map (hAdd finish) (hSub childLength),
    Measure.map_map (hSub length) (hAdd start)]
  congr 1
  funext t
  simp only [Function.comp_apply]
  linarith

theorem event_reversal (tree : Tree) (h : Regular tree) :
    arrivals (reverse tree) = mirror (count tree : ℝ) (departures tree) ∧
      departures (reverse tree) = mirror (count tree : ℝ) (arrivals tree) := by
  induction tree with
  | node n birth child ih =>
      have hBirth : Function.Injective (fun j => (birth j : ℝ)) :=
        Subtype.val_injective.comp h.1
      have hPosition (i : Fin n) :
          position (fun j => (unitInterval.symm (birth j) : ℝ))
            (fun j => (count (reverse (child j)) : ℝ)) i =
          (count (.node n birth child) : ℝ) -
            position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i - (count (child i) : ℝ) := by
        simpa only [unitInterval.coe_symm_eq, count_reverse, count,
          Nat.cast_add, Nat.cast_one, Nat.cast_sum] using
          position_reversal (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) hBirth i
      have hShift (i : Fin n) (events reversedEvents : Measure ℝ)
          (he : reversedEvents = mirror (count (child i) : ℝ) events) :
          reversedEvents.map (fun t => t + position (fun j => (unitInterval.symm (birth j) : ℝ))
            (fun j => (count (reverse (child j)) : ℝ)) i) =
          mirror (count (.node n birth child) : ℝ)
            (events.map (fun t => t + position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i)) := by
        rw [he]
        exact mirror_shift _ _ _ _ _ (hPosition i)
      have hm : Measurable (fun t : ℝ => (count (.node n birth child) : ℝ) - t) :=
        measurable_const.sub measurable_id
      constructor
      · change Measure.dirac 0 + _ = mirror _ (Measure.dirac _ + _)
        rw [mirror, Measure.map_add _ _ hm, Measure.map_dirac' hm,
          sub_self, Measure.map_finset_sum' hm.aemeasurable]
        apply congrArg (fun μ : Measure ℝ => Measure.dirac 0 + μ)
        apply Finset.sum_congr rfl
        intro i _
        exact hShift i _ _ ((ih i (h.2 i)).1)
      · change Measure.dirac (count (reverse (.node n birth child)) : ℝ) + _ =
          mirror _ (Measure.dirac 0 + _)
        rw [count_reverse, mirror, Measure.map_add _ _ hm, Measure.map_dirac' hm,
          sub_zero, Measure.map_finset_sum' hm.aemeasurable]
        apply congrArg (fun μ : Measure ℝ => Measure.dirac (count (.node n birth child) : ℝ) + μ)
        apply Finset.sum_congr rfl
        intro i _
        exact hShift i _ _ ((ih i (h.2 i)).2)

noncomputable def clip (length t : ℝ) : ℝ := min length (max 0 t)

theorem clip_complement (length t : ℝ) (hLength : 0 ≤ length) :
    clip length (length - t) = length - clip length t := by
  unfold clip
  by_cases ht : t ≤ 0
  · rw [max_eq_left ht, min_eq_right hLength]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · by_cases hL : length ≤ t
    · rw [max_eq_left (by linarith), min_eq_right hLength,
        max_eq_right (by linarith), min_eq_left hL]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), min_eq_right (by linarith)]

/-- Total busy time minus the service consumed by direct interruptions.
The recursive packet records below retain all individual cumulative services. -/
noncomputable def rootService : Tree → ℝ → ℝ
  | .node n birth child, t => clip (count (.node n birth child) : ℝ) t -
      ∑ i : Fin n, clip (count (child i) : ℝ)
        (t - position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i)

theorem rootService_reversal (tree : Tree) (h : Regular tree) (t : ℝ) :
    rootService (reverse tree) ((count tree : ℝ) - t) = 1 - rootService tree t := by
  cases tree with
  | node n birth child =>
      have hBirth : Function.Injective (fun j => (birth j : ℝ)) := Subtype.val_injective.comp h.1
      have hPosition (i : Fin n) :
          position (fun j => (unitInterval.symm (birth j) : ℝ)) (fun j => (count (reverse (child j)) : ℝ)) i =
          (count (.node n birth child) : ℝ) -
            position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i - (count (child i) : ℝ) := by
        simpa only [unitInterval.coe_symm_eq, count_reverse, count,
          Nat.cast_add, Nat.cast_one, Nat.cast_sum] using
          position_reversal (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) hBirth i
      have hTerm (i : Fin n) :
          clip (count (reverse (child i)) : ℝ)
            (((count (.node n birth child) : ℝ) - t) -
              position (fun j => (unitInterval.symm (birth j) : ℝ)) (fun j => (count (reverse (child j)) : ℝ)) i) =
          (count (child i) : ℝ) - clip (count (child i) : ℝ)
            (t - position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i) := by
        rw [hPosition, count_reverse]
        have hArg : ((count (.node n birth child) : ℝ) - t) -
            ((count (.node n birth child) : ℝ) -
              position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i - (count (child i) : ℝ)) =
            (count (child i) : ℝ) -
              (t - position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i) := by ring
        rw [hArg, clip_complement _ _ (Nat.cast_nonneg _)]
      change clip _ _ - _ = 1 - rootService (.node n birth child) t
      have hCount : count (.node n (fun i => unitInterval.symm (birth i)) (fun i => reverse (child i))) =
          count (.node n birth child) := count_reverse (.node n birth child)
      rw [hCount, clip_complement _ _ (Nat.cast_nonneg _)]
      simp_rw [hTerm]
      simp only [rootService, Finset.sum_sub_distrib, count, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      ring

structure Packet where
  arrival : ℝ
  departure : ℝ
  service : ℝ → ℝ

def Packet.shift (offset : ℝ) (packet : Packet) : Packet :=
  ⟨packet.arrival + offset, packet.departure + offset, fun t => packet.service (t - offset)⟩

def Packet.reverse (length : ℝ) (packet : Packet) : Packet :=
  ⟨length - packet.departure, length - packet.arrival, fun t => 1 - packet.service (length - t)⟩

theorem Packet.reverse_shift (packet : Packet) (length childLength start finish : ℝ)
    (h : finish = length - start - childLength) :
    (packet.shift start).reverse length = (packet.reverse childLength).shift finish := by
  cases packet with
  | mk a d service =>
      dsimp [Packet.shift, Packet.reverse]
      congr 1 <;> try linarith
      funext t
      congr 2
      linarith

noncomputable def packets : Tree → List Packet
  | .node n birth child =>
      ⟨0, (count (.node n birth child) : ℝ), rootService (.node n birth child)⟩ ::
      (List.finRange n).flatMap (fun i => (packets (child i)).map
        (Packet.shift (position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i)))

theorem packets_reversal (tree : Tree) (h : Regular tree) :
    packets (reverse tree) = (packets tree).map (Packet.reverse (count tree : ℝ)) := by
  induction tree with
  | node n birth child ih =>
      have hBirth : Function.Injective (fun j => (birth j : ℝ)) := Subtype.val_injective.comp h.1
      have hPosition (i : Fin n) :
          position (fun j => (unitInterval.symm (birth j) : ℝ)) (fun j => (count (reverse (child j)) : ℝ)) i =
          (count (.node n birth child) : ℝ) -
            position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i - (count (child i) : ℝ) := by
        simpa only [unitInterval.coe_symm_eq, count_reverse, count,
          Nat.cast_add, Nat.cast_one, Nat.cast_sum] using
          position_reversal (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) hBirth i
      change _ :: _ = List.map _ (_ :: _)
      rw [List.map_cons]
      congr 1
      · change Packet.mk 0 (count (reverse (.node n birth child)) : ℝ) _ =
          Packet.reverse _ ⟨0, _, _⟩
        rw [count_reverse]
        dsimp only [Packet.reverse]
        simp only [sub_self, sub_zero]
        congr 1
        funext t
        have hRoot := rootService_reversal (.node n birth child) h ((count (.node n birth child) : ℝ) - t)
        rw [sub_sub_cancel] at hRoot
        exact hRoot
      · rw [List.map_flatMap]
        apply List.flatMap_congr
        intro i _
        rw [ih i (h.2 i), List.map_map, List.map_map]
        apply List.map_congr_left
        intro packet _
        exact (Packet.reverse_shift packet _ _ _ _ (hPosition i)).symm

end ButterflyQueues.LCFSBusyTree
