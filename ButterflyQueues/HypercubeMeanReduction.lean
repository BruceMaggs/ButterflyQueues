module
public import ButterflyQueues.BypassStationaryRelabel
public import ButterflyQueues.HypercubeQueueBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.HypercubeMeanReduction
open Butterfly JointStationaryNetwork BypassStationaryRelabel
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_queue (state : Ω → History d) (hState : Measurable state)
    (n : ℕ) (v : Address d) :
    Measurable (fun sample => FifoPopulationAccounting.countOfWork (state sample n (v, true))) := by
  have hn : Measurable (fun sample => state sample n) := (measurable_pi_apply n).comp hState
  have hv : Measurable (fun sample => state sample n (v, true)) :=
    (measurable_pi_apply (v, true)).comp hn
  exact FifoPopulationAccounting.measurable_countOfWork.comp hv

def mean (P : Measure Ω) (state : Ω → History d) (n : ℕ) : ENNReal :=
  ∫⁻ sample, prefixPopulation n (state sample) ∂P

def queueMean (P : Measure Ω) (state : Ω → History d) (level : ℕ) (v : Address d) : ENNReal :=
  ∫⁻ sample, FifoPopulationAccounting.countOfWork (state sample level (v, true)) ∂P

def levelMean (P : Measure Ω) (state : Ω → History d) (level : ℕ) : ENNReal :=
  ∑ v : Address d, queueMean P state level v

theorem mean_zero (P : Measure Ω) (state : Ω → History d) : mean P state 0 = 0 := by
  simp [mean, prefixPopulation]

theorem mean_succ (P : Measure Ω) (state : Ω → History d) (hState : Measurable state) (n : ℕ) :
    mean P state (n + 1) = mean P state n + levelMean P state n := by
  have hq (v : Address d) : Measurable (fun sample =>
      FifoPopulationAccounting.countOfWork (state sample n (v, true))) :=
    measurable_queue state hState n v
  have hp : Measurable (fun sample => prefixPopulation n (state sample)) :=
    (measurable_prefixPopulation n).comp hState
  unfold mean levelMean queueMean
  calc
    _ = ∫⁻ sample, prefixPopulation n (state sample) +
        ∑ v : Address d, FifoPopulationAccounting.countOfWork (state sample n (v, true)) ∂P := by
      apply lintegral_congr
      intro sample
      exact Fin.sum_univ_castSucc _
    _ = _ := by
      rw [lintegral_add_left hp, lintegral_finsetSum' (μ := P) Finset.univ
        (f := fun (v : Address d) sample => FifoPopulationAccounting.countOfWork (state sample n (v, true)))
        (fun v _ => (hq v).aemeasurable)]

theorem mean_le_stages (P : Measure Ω) (state : Ω → History d) (C : ENNReal)
    (hRec : ∀ n < d, mean P state (n + 1) ≤ C + mean P state n)
    (n : ℕ) (hn : n ≤ d) : mean P state n ≤ (n : ENNReal) * C := by
  induction n with
  | zero => rw [mean_zero]; simp
  | succ n ih =>
    calc
      _ ≤ C + mean P state n := hRec n (by omega)
      _ ≤ C + (n : ENNReal) * C := add_le_add le_rfl (ih (by omega))
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem level_bound (P : Measure Ω) (state : Ω → History d) (hState : Measurable state)
    (C : ENNReal) (hC : C ≠ ⊤)
    (hRec : ∀ n < d, mean P state (n + 1) ≤ C + mean P state n) (j : Fin d) :
    levelMean P state j.val ≤ C := by
  have hn : mean P state j.val ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC)
      (mean_le_stages P state C hRec j.val j.isLt.le)
  have hh := hRec j.val j.isLt
  rw [mean_succ P state hState] at hh
  exact ENNReal.le_of_add_le_add_left hn (hh.trans_eq (add_comm _ _))

/-- The expectation algebra after the concrete network recurrence has
been established. The recurrence is an explicit hypothesis; this theorem
does not claim to supply the stochastic network comparison. -/
theorem edge_bound_of_prefix_recurrence (P : Measure Ω) (state : Ω → History d)
    (hState : Measurable state) (B : ENNReal) (hB : B ≠ ⊤)
    (hRec : ∀ n < d, mean P state (n + 1) ≤ (∑ _v : Address d, B) + mean P state n)
    (hRows : ∀ (j : Fin d) (v w : Address d), queueMean P state j.val v = queueMean P state j.val w)
    (edge : Hypercube.Edge d) : queueMean P state edge.2.val edge.1 ≤ B := by
  have hh := level_bound P state hState (∑ _v : Address d, B)
    (ENNReal.sum_ne_top.mpr (fun _ _ => hB)) hRec edge.2
  have he : levelMean P state edge.2.val =
      (Fintype.card (Address d) : ENNReal) * queueMean P state edge.2.val edge.1 := by
    unfold levelMean
    calc
      _ = ∑ _v : Address d, queueMean P state edge.2.val edge.1 :=
        Finset.sum_congr rfl (fun v _ => hRows edge.2 v edge.1)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [he] at hh
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  exact (ENNReal.mul_le_mul_iff_right
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card (Address d) ≠ 0))
    (ENNReal.natCast_ne_top _)).mp hh

theorem node_bound_of_prefix_recurrence (P : Measure Ω) (state : Ω → History d)
    (hState : Measurable state) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (hRec : ∀ n < d, mean P state (n + 1) ≤
      (∑ _v : Address d, ENNReal.ofReal (Hypercube.edgeBound rate p)) + mean P state n)
    (hRows : ∀ (j : Fin d) (v w : Address d), queueMean P state j.val v = queueMean P state j.val w)
    (node : Hypercube.Node d) :
    (∫⁻ sample, ∑ bit : Fin d,
      FifoPopulationAccounting.countOfWork (state sample bit.val (node, true)) ∂P) ≤
      ENNReal.ofReal (Hypercube.nodeBound d rate p) := by
  apply Hypercube.node_bound_of_edge_bounds P
    (fun edge sample => FifoPopulationAccounting.countOfWork (state sample edge.2.val (edge.1, true)))
    (fun edge => (measurable_queue state hState edge.2.val edge.1).aemeasurable)
    rate p hLoad node
  intro bit
  exact edge_bound_of_prefix_recurrence P state hState _ ENNReal.ofReal_ne_top hRec hRows (node, bit)

end ButterflyQueues.HypercubeMeanReduction
