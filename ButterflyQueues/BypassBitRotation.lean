module
public import ButterflyQueues.BypassStationaryRelabel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassBitRotation
open Butterfly BypassStationaryRelabel
variable {d : ℕ}

def successor (stage : Fin d) : Fin d :=
  if h : stage.val + 1 < d then ⟨stage.val + 1, h⟩
  else ⟨0, by have := stage.isLt; omega⟩

theorem successor_predecessor (stage : Fin d) :
    successor (BypassPoissonBoundary.incomingStage stage) = stage := by
  have hv (i : Fin d) : (successor i).val = if i.val + 1 < d then i.val + 1 else 0 := by
    unfold successor
    split_ifs <;> rfl
  have hp (i : Fin d) : (BypassPoissonBoundary.incomingStage i).val =
      if i.val = 0 then d - 1 else i.val - 1 := by
    unfold BypassPoissonBoundary.incomingStage
    split_ifs <;> rfl
  apply Fin.ext
  change (successor (BypassPoissonBoundary.incomingStage stage)).val = stage.val
  rw [hv, hp]
  have := stage.isLt
  split_ifs <;> omega

theorem predecessor_successor (stage : Fin d) :
    BypassPoissonBoundary.incomingStage (successor stage) = stage := by
  have hv (i : Fin d) : (successor i).val = if i.val + 1 < d then i.val + 1 else 0 := by
    unfold successor
    split_ifs <;> rfl
  have hp (i : Fin d) : (BypassPoissonBoundary.incomingStage i).val =
      if i.val = 0 then d - 1 else i.val - 1 := by
    unfold BypassPoissonBoundary.incomingStage
    split_ifs <;> rfl
  apply Fin.ext
  change (BypassPoissonBoundary.incomingStage (successor stage)).val = stage.val
  simp only [hp, hv]
  have := stage.isLt
  split_ifs <;> simp_all <;> omega

def bits : Fin d ≃ Fin d where
  toFun := successor
  invFun := BypassPoissonBoundary.incomingStage
  left_inv := predecessor_successor
  right_inv := successor_predecessor

def rows : Address d ≃ Address d where
  toFun v i := v (bits.symm i)
  invFun v i := v (bits i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem flip (stage : Fin d) (v : Address d) :
    rows (flipBit stage v) = flipBit (bits stage) (rows v) := by
  funext i
  have he : bits.symm i = stage ↔ i = bits stage := by
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  change flipBit stage v (bits.symm i) = flipBit (bits stage) (rows v) i
  by_cases hi : i = bits stage
  · rw [he.mpr hi, hi, flipBit_apply_self, flipBit_apply_self]
    change (!v stage) = !(v (bits.symm (bits stage)))
    rw [Equiv.symm_apply_apply]
  · rw [flipBit_apply_of_ne _ _ _ (fun h => hi (he.mp h)), flipBit_apply_of_ne _ _ _ hi]
    rfl

/-- A cyclic row-bit rotation identifies a prefix's incoming wiring
with the wiring of the equally long downstream tail. -/
def model (rate : NNReal) (p : unitInterval) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (stages : List (Fin d)) :
    Relabel (BypassJointStationaryNetwork.iterate hr hp hp' hLoad
      (stages.map BypassPoissonBoundary.incomingStage)
      (BypassJointStationaryNetwork.source (BypassPoissonBoundary.layer d hr hp hp')))
    (BypassJointStationaryNetwork.iterate hr hp hp' hLoad stages
      (BypassJointStationaryNetwork.source (BypassPoissonBoundary.layer d hr hp hp'))) rows := by
  have R := BypassStationaryRelabel.iterate (e := rows) bits flip hr hp hp' hLoad
    (stages.map BypassPoissonBoundary.incomingStage) (source rows hr hp hp')
  simpa only [List.map_map, Function.comp_def, show (fun i : Fin d => bits
    (BypassPoissonBoundary.incomingStage i)) = id from funext successor_predecessor,
    List.map_id_fun, List.map_id] using R

end ButterflyQueues.BypassBitRotation
