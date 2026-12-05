module
public import ButterflyQueues.PoissonPattern
public import Mathlib.MeasureTheory.Constructions.UnitInterval

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonFirstKernel
open PoissonPattern
local instance : Inhabited unitInterval := ⟨0⟩

abbrev Cloud := ℕ × (ℕ → unitInterval)
def above : Set (unitInterval × List unitInterval) := {pair | pair.2 ∈ inside (Set.Ioi pair.1)}

theorem measurableSet_above : MeasurableSet above := by
  change MeasurableSet {pair : unitInterval × List unitInterval |
    ∀ k : ℕ, k < pair.2.length → pair.1 < pair.2[k]?.getD default}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  convert (measurableSet_lt (measurable_const : Measurable (fun _ : unitInterval × List unitInterval => k))
    (FiniteListSpace.measurable_length.comp measurable_snd)).compl.union
      (measurableSet_lt measurable_fst ((FiniteListSpace.measurable_getD k).comp measurable_snd)) using 1
  ext pair
  exact imp_iff_not_or

def restrictedTest (F : unitInterval × List unitInterval → ℝ≥0∞) : unitInterval × List unitInterval → ℝ≥0∞ :=
  above.indicator F

def minTest (F : unitInterval × List unitInterval → ℝ≥0∞) (pair : unitInterval × Cloud) : ℝ≥0∞ :=
  restrictedTest F (pair.1, encode pair.2)

theorem measurable_minTest {F : unitInterval × List unitInterval → ℝ≥0∞} (hF : Measurable F) :
    Measurable (minTest F) :=
  (hF.indicator measurableSet_above).comp
    (measurable_fst.prodMk (measurable_encode.comp measurable_snd))

theorem restrictedTest_apply (F : unitInterval × List unitInterval → ℝ≥0∞)
    (x : unitInterval) (list : List unitInterval) :
    restrictedTest F (x, list) = (inside (Set.Ioi x)).indicator (fun list => F (x, list)) list := rfl

/-- Joint first-point/remaining-pattern kernel for the actual
Poisson-count/uniform-mark cloud. The left side selects a point only
when every other used mark is strictly later. The test function retains
all remaining marks together. -/
theorem first_point_kernel (rate : ℝ≥0)
    (F : unitInterval × List unitInterval → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample
      ∂PoissonCloud.law rate (volume : Measure unitInterval)) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x : ℝ))) *
          ∫⁻ list, F (x, list) ∂law rate ((volume : Measure unitInterval).restrict (Set.Ioi x)) := by
  rw [PoissonCloudMecke.mecke rate (volume : Measure unitInterval) (minTest F) (measurable_minTest hF)]
  congr 1
  apply lintegral_congr
  intro x
  let G : List unitInterval → ℝ≥0∞ := (inside (Set.Ioi x)).indicator (fun list => F (x, list))
  have hG : Measurable G := (hF.comp (measurable_const.prodMk measurable_id)).indicator
    (measurableSet_inside measurableSet_Ioi)
  have hComplement : (volume : Measure unitInterval).real (Set.Ioi x)ᶜ = (x : ℝ) := by
    rw [Set.compl_Ioi]
    change ((volume : Measure unitInterval) (Set.Iic x)).toReal = _
    rw [unitInterval.volume_Iic, ENNReal.toReal_ofReal x.property.1]
  change (∫⁻ sample : Cloud, restrictedTest F (x, encode sample)
    ∂PoissonCloud.law rate (volume : Measure unitInterval)) = _
  simp_rw [restrictedTest_apply]
  calc
    (∫⁻ sample : Cloud, G (encode sample) ∂PoissonCloud.law rate (volume : Measure unitInterval)) =
        ∫⁻ list, G list ∂law rate (volume : Measure unitInterval) := by
      rw [← encoded_cloud_law rate (volume : Measure unitInterval), lintegral_map hG measurable_encode]
    _ = ∫⁻ list, F (x, list) ∂(law rate (volume : Measure unitInterval)).restrict (inside (Set.Ioi x)) :=
      lintegral_indicator (measurableSet_inside measurableSet_Ioi) _
    _ = _ := by
      rw [restrict_inside rate (volume : Measure unitInterval) measurableSet_Ioi,
        lintegral_smul_measure, hComplement]
      rfl

end ButterflyQueues.PoissonFirstKernel
