module
public import ButterflyQueues.FifoNetwork
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Probability.Independence.Basic
set_option linter.style.header false
@[expose] public section
namespace ButterflyQueues.Butterfly

/-- Sources that can reach an address after the first `level` bit stages.
Bits at later stages have not been changed. -/
def sourceCone {dimension : ℕ} (level : ℕ) (address : Address dimension) : Set (Address dimension) :=
  {source | ∀ bit : Fin dimension, level ≤ bit.val → source bit = address bit}

/-- The two predecessor ports of a switch have disjoint first-level
source sets. This is the geometric input to stream independence. -/
theorem predecessor_sourceCones_disjoint {dimension : ℕ} (stage : Fin dimension) (address : Address dimension) :
    Disjoint (sourceCone stage.val address) (sourceCone stage.val (flipBit stage address)) := by
  apply Set.disjoint_left.mpr
  intro source hLeft hRight
  have hl := hLeft stage le_rfl
  have hr := hRight stage le_rfl
  simp only [flipBit_apply_self] at hr
  have h : address stage = !(address stage) := hl.symm.trans hr
  cases he : address stage <;> simp [he] at h

/-- Moving back one level splits a source cone into precisely the two
disjoint predecessor cones, retaining all possible earlier routing paths. -/
theorem sourceCone_succ {dimension : ℕ} (stage : Fin dimension) (address : Address dimension) :
    sourceCone (stage.val + 1) address =
      sourceCone stage.val address ∪ sourceCone stage.val (flipBit stage address) := by
  ext source
  constructor
  · intro h
    by_cases hStage : source stage = address stage
    · left
      intro bit hb
      by_cases he : bit = stage
      · subst bit; exact hStage
      · exact h bit (by have hn : bit.val ≠ stage.val := fun hv => he (Fin.ext hv); omega)
    · right
      intro bit hb
      by_cases he : bit = stage
      · subst bit
        simp only [flipBit_apply_self]
        cases hs : source stage <;> cases ha : address stage <;> simp_all
      · rw [flipBit_apply_of_ne stage bit address he]
        exact h bit (by have hn : bit.val ≠ stage.val := fun hv => he (Fin.ext hv); omega)
  · intro h
    rcases h with h | h
    · intro bit hb; exact h bit (by omega)
    · intro bit hb
      have he : bit ≠ stage := by intro he; subst bit; omega
      have hv := h bit (by omega)
      simpa only [flipBit_apply_of_ne stage bit address he] using hv

theorem sourceCone_zero {dimension : ℕ} (address : Address dimension) : sourceCone 0 address = {address} := by
  ext source
  constructor
  · intro h
    apply funext
    intro bit
    exact h bit (Nat.zero_le _)
  · intro h
    have he : source = address := h
    subst source
    intro bit hb; rfl

/-- Measurable streams built from the disjoint predecessor source cones
are independent whenever the underlying per-address innovations are jointly
independent. Independence of the streams themselves is a conclusion. -/
theorem predecessor_functions_independent {dimension : ℕ} {Ω E F G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : MeasureTheory.Measure Ω) (X : Address dimension → Ω → E)
    (hIndep : ProbabilityTheory.iIndepFun X μ) (hX : ∀ address, Measurable (X address))
    (stage : Fin dimension) (address : Address dimension)
    (left : (sourceCone stage.val address → E) → F)
    (right : (sourceCone stage.val (flipBit stage address) → E) → G)
    (hLeft : Measurable left) (hRight : Measurable right) :
    ProbabilityTheory.IndepFun
      (fun ω => left (fun i => X i ω)) (fun ω => right (fun i => X i ω)) μ := by
  exact (hIndep.indepFun_set _ _ (predecessor_sourceCones_disjoint stage address) hX).comp hLeft hRight
end ButterflyQueues.Butterfly
