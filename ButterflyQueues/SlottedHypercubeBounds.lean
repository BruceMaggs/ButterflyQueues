module
public import ButterflyQueues.HypercubeQueueBounds
public import ButterflyQueues.SlottedBypassPopulation
set_option linter.style.header false
@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ButterflyQueues.SlottedHypercubeBounds
open SlottedTime

/-- A proposed uniform bound, with the synchronization allowance charged
at the transmitting edge rather than at zero-service local ports. -/
def edgeBound (rate : NNReal) (p : unitInterval) (c : Clock) : ℝ :=
  Hypercube.edgeBound rate p + 3 * ((rate : ℝ) * p) * c.width / 2

def nodeBound (d : ℕ) (rate : NNReal) (p : unitInterval) (c : Clock) : ℝ :=
  d * edgeBound rate p c

theorem edgeBound_nonneg (rate : NNReal) (p : unitInterval) (c : Clock)
    (hLoad : (rate : ℝ) * p < 1) : 0 ≤ edgeBound rate p c := by
  unfold edgeBound
  exact add_nonneg (Hypercube.edgeBound_nonneg rate p hLoad)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg rate.coe_nonneg p.property.1)) c.width_pos.le) (by norm_num))

@[simp] theorem edgeBound_zero_rate (p : unitInterval) (c : Clock) : edgeBound 0 p c = 0 := by
  simp [edgeBound]
@[simp] theorem edgeBound_zero_routing (rate : NNReal) (c : Clock) : edgeBound rate 0 c = 0 := by
  simp [edgeBound]
@[simp] theorem nodeBound_zero_dimension (rate : NNReal) (p : unitInterval) (c : Clock) :
    nodeBound 0 rate p c = 0 := by simp [nodeBound]

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The stochastic transfer step, conditional on a two-sided stationary
arrival-rank coupling. The original edge process need only have intensity
`λp`; its arrivals need not be Poisson. -/
theorem per_edge_of_stationary_coupling (μ : Measure Ω)
    (process : MeasureCampbell.Process Ω μ)
    (rate : NNReal) (p : unitInterval) (c : Clock)
    (hLoad : (rate : ℝ) * p < 1)
    (birth : Ω → LittleLaw.PacketMark → ℝ)
    {phase : ℝ} (hp : 0 ≤ phase) (hp' : phase < c.width)
    (hBirth : ∀ᵐ sample ∂μ, ∀ᵐ packet ∂process.events sample,
      SlottedBypassRounding.upper c (birth sample packet) =
        SlottedBypassRounding.upper c packet.1)
    (hRate : process.rate = ENNReal.ofReal ((rate : ℝ) * p))
    (hMean : process.rate * process.meanDelay ≤ ENNReal.ofReal (Hypercube.edgeBound rate p)) :
    (∫⁻ sample, SlottedBypassPopulation.population c birth process.events phase sample ∂μ) ≤
      ENNReal.ofReal (edgeBound rate p c) := by
  have hr : 0 ≤ (rate : ℝ) * p := mul_nonneg rate.coe_nonneg p.property.1
  have ht : 0 ≤ (rate : ℝ) * p * c.width := mul_nonneg hr c.width_pos.le
  calc
    _ ≤ process.rate * process.meanDelay + process.rate * ENNReal.ofReal c.width :=
      SlottedBypassPopulation.mean_population_le process c birth hp hp' hBirth
    _ ≤ ENNReal.ofReal (Hypercube.edgeBound rate p) +
        ENNReal.ofReal ((rate : ℝ) * p) * ENNReal.ofReal c.width := by
      rw [hRate] at hMean ⊢
      exact add_le_add hMean le_rfl
    _ = ENNReal.ofReal (Hypercube.edgeBound rate p + (rate : ℝ) * p * c.width) := by
      rw [← ENNReal.ofReal_mul hr,
        ENNReal.ofReal_add (Hypercube.edgeBound_nonneg rate p hLoad) ht]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [edgeBound]; nlinarith)

/-- Transfer lemma with explicit obligations: `eligible` counts packets
already eligible at the last grid boundary; `pending` counts packets
waiting for their first transmitting slot. This does not assert that an
arbitrary mixed-service network satisfies these two mean estimates. -/
theorem per_edge_of_decomposition (μ : Measure Ω)
    (queue eligible pending : Hypercube.Edge d → Ω → ENNReal)
    (hEligible : ∀ edge, AEMeasurable (eligible edge) μ)
    (rate : NNReal) (p : unitInterval) (c : Clock)
    (hLoad : (rate : ℝ) * p < 1) (edge : Hypercube.Edge d)
    (hSplit : ∀ᵐ sample ∂μ, queue edge sample ≤ eligible edge sample + pending edge sample)
    (hBatch : (∫⁻ sample, eligible edge sample ∂μ) ≤ ENNReal.ofReal (Hypercube.edgeBound rate p))
    (hPending : (∫⁻ sample, pending edge sample ∂μ) ≤
      ENNReal.ofReal (3 * ((rate : ℝ) * p) * c.width / 2)) :
    (∫⁻ sample, queue edge sample ∂μ) ≤ ENNReal.ofReal (edgeBound rate p c) := by
  calc
    _ ≤ ∫⁻ sample, eligible edge sample + pending edge sample ∂μ := lintegral_mono_ae hSplit
    _ = (∫⁻ sample, eligible edge sample ∂μ) + ∫⁻ sample, pending edge sample ∂μ :=
      lintegral_add_left' (hEligible edge) _
    _ ≤ ENNReal.ofReal (Hypercube.edgeBound rate p) +
        ENNReal.ofReal (3 * ((rate : ℝ) * p) * c.width / 2) := add_le_add hBatch hPending
    _ = _ := (ENNReal.ofReal_add (Hypercube.edgeBound_nonneg rate p hLoad)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg rate.coe_nonneg p.property.1)) c.width_pos.le) (by norm_num))).symm

/-- Summing per-edge estimates requires no independence between queues. -/
theorem per_node_of_edge_bounds (μ : Measure Ω)
    (queue : Hypercube.Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ)
    (rate : NNReal) (p : unitInterval) (c : Clock) (node : Hypercube.Node d)
    (hEdge : ∀ bit, (∫⁻ sample, queue (node, bit) sample ∂μ) ≤
      ENNReal.ofReal (edgeBound rate p c)) :
    (∫⁻ sample, Hypercube.nodePopulation queue node sample ∂μ) ≤
      ENNReal.ofReal (nodeBound d rate p c) := by
  unfold Hypercube.nodePopulation
  rw [lintegral_finsetSum' Finset.univ (fun bit _ => hMeas (node, bit))]
  calc
    _ ≤ ∑ _bit : Fin d, ENNReal.ofReal (edgeBound rate p c) :=
      Finset.sum_le_sum (fun bit _ => hEdge bit)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nodeBound, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

theorem real_per_node_of_edge_bounds (μ : Measure Ω)
    (queue : Hypercube.Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ)
    (rate : NNReal) (p : unitInterval) (c : Clock)
    (hLoad : (rate : ℝ) * p < 1) (node : Hypercube.Node d)
    (hEdge : ∀ bit, (∫⁻ sample, queue (node, bit) sample ∂μ) ≤
      ENNReal.ofReal (edgeBound rate p c)) :
    Integrable (fun sample => (Hypercube.nodePopulation queue node sample).toReal) μ ∧
      (∫ sample, (Hypercube.nodePopulation queue node sample).toReal ∂μ) ≤ nodeBound d rate p c := by
  have hm := Hypercube.aemeasurable_nodePopulation μ queue hMeas node
  have hb := per_node_of_edge_bounds μ queue hMeas rate p c node hEdge
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hf, ?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hf)]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Nat.cast_nonneg d) (edgeBound_nonneg rate p c hLoad)) hb

theorem real_per_edge_of_bound (μ : Measure Ω)
    (queue : Hypercube.Edge d → Ω → ENNReal)
    (hMeas : ∀ edge, AEMeasurable (queue edge) μ)
    (rate : NNReal) (p : unitInterval) (c : Clock)
    (hLoad : (rate : ℝ) * p < 1) (edge : Hypercube.Edge d)
    (hEdge : (∫⁻ sample, queue edge sample ∂μ) ≤ ENNReal.ofReal (edgeBound rate p c)) :
    Integrable (fun sample => (queue edge sample).toReal) μ ∧
      (∫ sample, (queue edge sample).toReal ∂μ) ≤ edgeBound rate p c := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEdge
  refine ⟨integrable_toReal_of_lintegral_ne_top (hMeas edge) hf, ?_⟩
  rw [integral_toReal (hMeas edge) (ae_lt_top' (hMeas edge) hf)]
  exact ENNReal.toReal_le_of_le_ofReal (edgeBound_nonneg rate p c hLoad) hEdge

end ButterflyQueues.SlottedHypercubeBounds
