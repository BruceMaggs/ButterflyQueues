module
public import ButterflyQueues.PSSourceAllWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSSourceAtWindows

def input (left time : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.restrict (Ioc left time)).map (fun x => x - left)

theorem input_centered (left time : ℝ) (h : left ≤ time) (μ : Measure ℝ) :
    input left time μ = PSSourcePastReplay.input (time - left).toNNReal (BilateralRenewal.moveOrigin time μ) := by
  unfold input PSSourcePastReplay.input BilateralRenewal.moveOrigin
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr h),
    Measure.restrict_map (by fun_prop) measurableSet_Ioc,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : ℝ => x - time) ⁻¹' Ioc (-(time - left)) 0 = Ioc left time := by
    ext x
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [he]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  ring

/-- Arbitrarily long past windows reconstruct the causal PS state at
any fixed real observation time, with a path-dependent finite threshold. -/
theorem source_windows {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∃ N : ℕ, ∀ left : ℝ,
      left ≤ time - N →
      PSFiniteReconstruction.reconstruct (time - left).toNNReal (input left time μ) =
        PSJointQueue.stateFromInput time μ := by
  have hWindows := (EquilibriumExponential.moveOrigin_preserving rate time).quasiMeasurePreserving.ae
    (PSSourceAllWindows.source_reconstruction hr hRate)
  filter_upwards [hWindows, PSJointQueue.input_state_covariant hr time] with μ hw hc
  obtain ⟨N, hN⟩ := hw
  refine ⟨N, ?_⟩
  intro left hl
  have hLt : left ≤ time := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hSize : (N : NNReal) ≤ (time - left).toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_natCast, Real.coe_toNNReal _ (sub_nonneg.mpr hLt)]
    linarith
  rw [input_centered left time hLt]
  exact (hN _ hSize).trans hc.symm

theorem path_windows {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) :
    ∀ᵐ path ∂PSCycles.pathLaw rate, ∃ N : ℕ, ∀ left : ℝ,
      left ≤ time - N →
      PSFiniteReconstruction.reconstruct (time - left).toNNReal
        (input left time (LCFSCycles.arrivalProcess path)) = PSJointQueue.pathState time path :=
  (PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae (source_windows hr hRate time)
end ButterflyQueues.PSSourceAtWindows
