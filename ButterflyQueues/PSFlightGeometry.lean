module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PSFlightGeometry

/-- At population n+1, the first residual r reaches zero after (n+1)r
units of physical time; all other residuals have lost exactly r. -/
def flight (n : ℕ) (data : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (((n + 1 : ℕ) : ℝ) * data.1, fun i => data.2 i - data.1)

def inverseFlight (n : ℕ) (data : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (data.1 / ((n + 1 : ℕ) : ℝ), fun i => data.2 i + data.1 / ((n + 1 : ℕ) : ℝ))

theorem inverse_flight (n : ℕ) (data : ℝ × (Fin n → ℝ)) : inverseFlight n (flight n data) = data := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  apply Prod.ext
  · change (((n + 1 : ℕ) : ℝ) * data.1) / ((n + 1 : ℕ) : ℝ) = data.1
    field_simp <;> ring
  · funext i
    change data.2 i - data.1 + (((n + 1 : ℕ) : ℝ) * data.1) / ((n + 1 : ℕ) : ℝ) = data.2 i
    field_simp <;> ring

theorem flight_inverse (n : ℕ) (data : ℝ × (Fin n → ℝ)) : flight n (inverseFlight n data) = data := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  apply Prod.ext
  · change ((n + 1 : ℕ) : ℝ) * (data.1 / ((n + 1 : ℕ) : ℝ)) = data.1
    field_simp <;> ring
  · funext i
    change data.2 i + data.1 / ((n + 1 : ℕ) : ℝ) - data.1 / ((n + 1 : ℕ) : ℝ) = data.2 i
    ring

theorem measurable_flight (n : ℕ) : Measurable (flight n) := by
  exact (measurable_const.mul measurable_fst).prodMk
    (measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst))

theorem measurable_inverseFlight (n : ℕ) : Measurable (inverseFlight n) := by
  exact (measurable_fst.div_const _).prodMk
    (measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp measurable_snd).add (measurable_fst.div_const _)))

def chart (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) where
  toFun := flight n
  invFun := inverseFlight n
  left_inv := inverse_flight n
  right_inv := flight_inverse n
  measurable_toFun := measurable_flight n
  measurable_invFun := measurable_inverseFlight n

/-- Translation by the common elapsed virtual service has unit Jacobian. -/
theorem shear_preserving (n : ℕ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (fun data : ℝ × (Fin n → ℝ) => (data.1, fun i => data.2 i - data.1))
      (μ.prod volume) (μ.prod volume) := by
  exact (MeasurePreserving.id μ).skew_product
    (g := fun (x : ℝ) (r : Fin n → ℝ) => fun i => r i - x)
    (measurable_pi_iff.mpr
      (fun i => ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst))
    (Eventually.of_forall (fun x =>
      (measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) (fun _ => x)).map_eq))

theorem clock_preserving (n : ℕ) :
    MeasurePreserving (fun r : ℝ => ((n + 1 : ℕ) : ℝ) * r)
      (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) • volume) volume := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rw [Measure.map_smul _ (show Measurable (fun r : ℝ => ((n + 1 : ℕ) : ℝ) * r) from
    measurable_const.mul measurable_id).aemeasurable]
  have h := Real.smul_map_volume_mul_left (show (((n + 1 : ℕ) : ℝ)) ≠ 0 by positivity)
  simpa only [abs_of_nonneg (show 0 ≤ (((n + 1 : ℕ) : ℝ)) by positivity)] using h

/-- Exact normal-flux change of variables. The (n+1) factor is proved
from the physical completion clock, rather than postulated as balance. -/
theorem flight_preserving (n : ℕ) :
    MeasurePreserving (flight n)
      ((ENNReal.ofReal ((n + 1 : ℕ) : ℝ) • (volume : Measure ℝ)).prod volume)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  have hScale := (clock_preserving n).prod (MeasurePreserving.id (volume : Measure (Fin n → ℝ)))
  have hShear := shear_preserving n (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) • volume)
  exact hScale.comp hShear
end ButterflyQueues.PSFlightGeometry