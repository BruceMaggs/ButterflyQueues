module
public import ButterflyQueues.RealRationalCounts
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.List.OfFn

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.FinitePointDecoder

abbrev Code := ℕ × (ℕ → ℝ)

def decodeCode (c : Code) : List ℝ := List.ofFn (fun i : Fin c.1 => c.2 i)

theorem measurable_decodeCode : Measurable decodeCode := by
  apply measurable_from_prod_countable_right
  intro n
  apply FiniteListSpace.measurable_of_coordinates
  · simpa only [decodeCode, List.length_ofFn] using (measurable_const : Measurable (fun _ : ℕ → ℝ => n))
  · intro k
    by_cases hk : k < n
    · simpa [decodeCode, List.getElem?_ofFn, hk] using (measurable_pi_apply k : Measurable (fun f : ℕ → ℝ => f k))
    · simp [decodeCode, hk]

theorem decode_code (list : List ℝ) : decodeCode (FiniteListSpace.code list) = list := by
  apply List.ext_getElem
  · simp [decodeCode, FiniteListSpace.code]
  · intro i hi hj
    simp [decodeCode, FiniteListSpace.code]

def Ordered (c : Code) : Prop := ∀ i j : ℕ, i ≤ j → j < c.1 → c.2 i ≤ c.2 j

def Valid (c : Code) : Prop := FiniteListSpace.code (decodeCode c) = c ∧ Ordered c

theorem measurableSet_ordered : MeasurableSet {c : Code | Ordered c} := by
  have hEach (i j : ℕ) : MeasurableSet {c : Code | i ≤ j → j < c.1 → c.2 i ≤ c.2 j} := by
    by_cases hij : i ≤ j
    · have hM := (measurableSet_lt (measurable_const : Measurable (fun _ : Code => j)) measurable_fst).compl.union
        (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply j).comp measurable_snd))
      convert hM using 1
      ext c
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    · simpa only [hij, false_implies, ofPred_true] using (MeasurableSet.univ : MeasurableSet (univ : Set Code))
  have hEq : {c : Code | Ordered c} = ⋂ i : ℕ, ⋂ j : ℕ, {c | i ≤ j → j < c.1 → c.2 i ≤ c.2 j} := by
    ext c
    simp only [Ordered, mem_ofPred_eq, mem_iInter]
  rw [hEq]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (hEach i))

theorem measurableSet_valid : MeasurableSet {c : Code | Valid c} :=
  (measurableSet_eq_fun (FiniteListSpace.measurable_code.comp measurable_decodeCode) measurable_id).inter measurableSet_ordered

abbrev SortedCodes := {c : Code // Valid c}

instance : StandardBorelSpace SortedCodes := measurableSet_valid.standardBorel

theorem decode_sorted (c : SortedCodes) : (decodeCode c.1).SortedLE := by
  rw [decodeCode, List.sortedLE_ofFn_iff]
  intro i j hij
  exact c.2.2 i j hij j.isLt

def pack (list : List ℝ) (hSorted : list.SortedLE) : SortedCodes := by
  refine ⟨FiniteListSpace.code list, congrArg FiniteListSpace.code (decode_code list), ?_⟩
  intro i j hij hj
  have hi : i < list.length := lt_of_le_of_lt hij hj
  simpa only [FiniteListSpace.code, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    using hSorted.getElem_le_getElem_of_le (hi := hi) (hj := hj) hij

instance : Nonempty SortedCodes := ⟨pack [] List.Pairwise.nil.sortedLE⟩

def countCode (c : SortedCodes) : (ℚ × ℚ) → ℝ≥0∞ :=
  RealRationalCounts.encode (FiniteCounting.counting (decodeCode c.1))

theorem measurable_countCode : Measurable countCode :=
  RealRationalCounts.measurable_encode.comp (FiniteCounting.measurable_counting.comp
    (measurable_decodeCode.comp measurable_subtypeVal))

theorem countCode_injective : Function.Injective countCode := by
  intro c d h
  have hList := RealRationalCounts.sorted_eq_of_encode_eq (decode_sorted c) (decode_sorted d) h
  apply Subtype.ext
  exact c.2.1.symm.trans ((congrArg FiniteListSpace.code hList).trans d.2.1)

theorem countEmbedding : MeasurableEmbedding countCode := measurable_countCode.measurableEmbedding countCode_injective

/-- A measurable canonical sorted enumeration of a finite point measure.
Outside the finite point-measure image its value is a fixed fallback. -/
def decode (μ : Measure ℝ) : List ℝ :=
  decodeCode (countEmbedding.invFun (RealRationalCounts.encode μ)).1

theorem measurable_decode : Measurable decode :=
  measurable_decodeCode.comp (measurable_subtypeVal.comp
    (countEmbedding.measurable_invFun.comp RealRationalCounts.measurable_encode))

theorem decode_counting (list : List ℝ) (hSorted : list.SortedLE) :
    decode (FiniteCounting.counting list) = list := by
  have hInput : countCode (pack list hSorted) = RealRationalCounts.encode (FiniteCounting.counting list) := by
    simp only [countCode, pack, decode_code]
  unfold decode
  rw [← hInput, countEmbedding.leftInverse_invFun]
  exact decode_code list

theorem decode_is_sorted (μ : Measure ℝ) : (decode μ).SortedLE :=
  decode_sorted (countEmbedding.invFun (RealRationalCounts.encode μ))

end ButterflyQueues.FinitePointDecoder
