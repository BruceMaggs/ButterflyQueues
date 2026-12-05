module
public import ButterflyQueues.EventuallyEqualLaws
public import Mathlib.Probability.Independence.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ButterflyQueues.EventualIndependence

/-- Almost-sure eventual equality preserves independence. The target
space needs no topology, so this applies directly to full residual stacks. -/
theorem of_eventually_equal {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : Ω → E} {Z : Ω → F}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hZ : Measurable Z)
    (hIndep : ∀ n, IndepFun (X n) Z P)
    (hEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y ω) : IndepFun Y Z P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hMarginal := EventuallyEqualLaws.probability_tendsto P hX hY hEq hs
  have hJointEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (X n ω, Z ω) = (Y ω, Z ω) := by
    filter_upwards [hEq] with ω hω
    filter_upwards [hω] with n hn
    rw [hn]
  have hJoint := EventuallyEqualLaws.probability_tendsto P
    (fun n => (hX n).prodMk hZ) (hY.prodMk hZ) hJointEq (hs.prod ht)
  change Tendsto (fun n => P ((X n) ⁻¹' s ∩ Z ⁻¹' t)) atTop (𝓝 (P (Y ⁻¹' s ∩ Z ⁻¹' t))) at hJoint
  have hProduct := ENNReal.Tendsto.mul_const hMarginal (Or.inr (measure_ne_top P (Z ⁻¹' t)))
  have hEqual : (fun n => P ((X n) ⁻¹' s ∩ Z ⁻¹' t)) =
      (fun n => P ((X n) ⁻¹' s) * P (Z ⁻¹' t)) := by
    funext n
    exact (hIndep n).measure_inter_preimage_eq_mul s t hs ht
  rw [← hEqual] at hProduct
  exact tendsto_nhds_unique hJoint hProduct
end ButterflyQueues.EventualIndependence
