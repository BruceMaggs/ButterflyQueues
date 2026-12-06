module
public import ButterflyQueues.BypassWiredNativeFifoHistory
public import ButterflyQueues.BypassStationaryRelabel
public import ButterflyQueues.BypassBitRotation
public import ButterflyQueues.BypassNativeFifoHistory
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassWiredSymmetry
open Butterfly BypassStationaryRelabel BypassWiredNativeFifoHistory
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem id_reference (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) (hn : n < d) :
    (model id hr hp hp' hLoad n hn).reference =
      (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun old => BypassJointStationaryNetwork.next hr hp hp' hLoad old
      ⟨n, by omega⟩) (ih (by omega))

def native (e : Address d ≃ Address d) (wire wire' : Fin d → Fin d)
    (hFlip : ∀ s v, e (flipBit (wire s) v) = flipBit (wire' s) (e v))
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    (n : ℕ) → (hn : n < d) →
      Relabel (model wire hr hp hp' hLoad n hn).reference
        (model wire' hr hp hp' hLoad n hn).reference e
  | 0, hn => next (source e hr hp hp')
      (hFlip (BypassPoissonBoundary.incomingStage ⟨0, hn⟩)) hr hp hp' hLoad
  | n + 1, hn => next (native e wire wire' hFlip hr hp hp' hLoad n (by omega))
      (hFlip ⟨n, by omega⟩) hr hp hp' hLoad

theorem inverse_rotation_flip (s : Fin d) (v : Address d) :
    BypassBitRotation.rows.symm (flipBit s v) =
      flipBit (BypassPoissonBoundary.incomingStage s) (BypassBitRotation.rows.symm v) := by
  have hh := congrArg BypassBitRotation.rows.symm
    (BypassBitRotation.flip (BypassBitRotation.bits.symm s) (BypassBitRotation.rows.symm v))
  have hb : BypassBitRotation.bits.symm s = BypassPoissonBoundary.incomingStage s := rfl
  have hc : BypassBitRotation.bits (BypassPoissonBoundary.incomingStage s) = s :=
    BypassBitRotation.successor_predecessor s
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hb, hc] using hh.symm

def rotate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) (hn : n < d) :
    Relabel (model id hr hp hp' hLoad n hn).reference
      (model BypassPoissonBoundary.incomingStage hr hp hp' hLoad n hn).reference
      BypassBitRotation.rows.symm :=
  native BypassBitRotation.rows.symm id BypassPoissonBoundary.incomingStage
    inverse_rotation_flip hr hp hp' hLoad n hn

theorem rotated_prefix_mean (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) (hn : n < d) (k : ℕ) (t : ℝ) :
    (∫⁻ sample, prefixPopulation k
      ((model BypassPoissonBoundary.incomingStage hr hp hp' hLoad n hn).reference.state t sample)
      ∂(model BypassPoissonBoundary.incomingStage hr hp hp' hLoad n hn).reference.base.measure) =
    ∫⁻ sample, prefixPopulation k ((model id hr hp hp' hLoad n hn).reference.state t sample)
      ∂(model id hr hp hp' hLoad n hn).reference.base.measure :=
  prefix_mean_eq (rotate hr hp hp' hLoad n hn) k t

end ButterflyQueues.BypassWiredSymmetry
