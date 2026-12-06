module
public import ButterflyQueues.Hypercube
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
set_option linter.style.header false
@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section

namespace ButterflyQueues.Hypercube

def edgeBound (rate : NNReal) (p : unitInterval) : ℝ :=
  ((rate : ℝ) * p) / (1 - (rate : ℝ) * p)

def nodeBound (d : ℕ) (rate : NNReal) (p : unitInterval) : ℝ :=
  d * edgeBound rate p

theorem edgeBound_nonneg (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) : 0 ≤ edgeBound rate p :=
  div_nonneg (mul_nonneg rate.coe_nonneg p.property.1) (sub_pos.mpr hLoad).le

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A node's physical population is the sum of its outgoing directed-edge
queue populations. Local straight transfers occupy no physical edge. -/
def nodePopulation (queue : Edge d → Ω → ENNReal) (node : Node d) (sample : Ω) : ENNReal :=
  ∑ bit : Fin d, queue (node, bit) sample

theorem aemeasurable_nodePopulation (μ : Measure Ω) (queue : Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ) (node : Node d) :
    AEMeasurable (nodePopulation queue node) μ := by
  change AEMeasurable (fun sample => ∑ bit : Fin d, queue (node, bit) sample) μ
  have he : (∑ bit : Fin d, fun sample => queue (node, bit) sample) =
      (fun sample => ∑ bit : Fin d, queue (node, bit) sample) := by
    funext sample
    exact Finset.sum_apply _ _ _
  rw [← he]
  exact Finset.aemeasurable_sum Finset.univ (fun bit _ => hMeas (node, bit))

/-- Summation needs no independence assumption. This theorem deliberately
exposes the per-edge bounds as hypotheses; establishing them for the
stationary FIFO network is a separate network comparison result. -/
theorem node_bound_of_edge_bounds (μ : Measure Ω) (queue : Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (node : Node d)
    (hEdge : ∀ bit, (∫⁻ sample, queue (node, bit) sample ∂μ) ≤ ENNReal.ofReal (edgeBound rate p)) :
    (∫⁻ sample, nodePopulation queue node sample ∂μ) ≤ ENNReal.ofReal (nodeBound d rate p) := by
  unfold nodePopulation
  rw [lintegral_finsetSum' Finset.univ (fun bit _ => hMeas (node, bit))]
  calc
    _ ≤ ∑ _bit : Fin d, ENNReal.ofReal (edgeBound rate p) :=
      Finset.sum_le_sum (fun bit _ => hEdge bit)
    _ = ENNReal.ofReal (nodeBound d rate p) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [nsmul_eq_mul]
      simp only [nodeBound, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

theorem node_expected_ne_top_of_edge_bounds (μ : Measure Ω) (queue : Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (node : Node d)
    (hEdge : ∀ bit, (∫⁻ sample, queue (node, bit) sample ∂μ) ≤ ENNReal.ofReal (edgeBound rate p)) :
    (∫⁻ sample, nodePopulation queue node sample ∂μ) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (node_bound_of_edge_bounds μ queue hMeas rate p hLoad node hEdge)

theorem real_node_bound_of_edge_bounds (μ : Measure Ω) (queue : Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (node : Node d)
    (hEdge : ∀ bit, (∫⁻ sample, queue (node, bit) sample ∂μ) ≤ ENNReal.ofReal (edgeBound rate p)) :
    Integrable (fun sample => (nodePopulation queue node sample).toReal) μ ∧
      (∫ sample, (nodePopulation queue node sample).toReal ∂μ) ≤ nodeBound d rate p := by
  have hm := aemeasurable_nodePopulation μ queue hMeas node
  have hf := node_expected_ne_top_of_edge_bounds μ queue hMeas rate p hLoad node hEdge
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hf, ?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hf)]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Nat.cast_nonneg d) (edgeBound_nonneg rate p hLoad))
    (node_bound_of_edge_bounds μ queue hMeas rate p hLoad node hEdge)

@[simp] theorem edgeBound_zero_rate (p : unitInterval) : edgeBound 0 p = 0 := by simp [edgeBound]
@[simp] theorem edgeBound_zero_routing (rate : NNReal) : edgeBound rate 0 = 0 := by simp [edgeBound]
@[simp] theorem edgeBound_all_diagonal (rate : NNReal) :
    edgeBound rate 1 = (rate : ℝ) / (1 - (rate : ℝ)) := by simp [edgeBound]
@[simp] theorem nodeBound_zero_dimension (rate : NNReal) (p : unitInterval) : nodeBound 0 rate p = 0 := by
  simp [nodeBound]

end ButterflyQueues.Hypercube
