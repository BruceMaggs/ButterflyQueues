module
public import ButterflyQueues.PoissonMergeFamily
public import ButterflyQueues.LCFSRoutedLayer
public import ButterflyQueues.Butterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.ButterflyPoissonMerges
open Butterfly RoutedPoissonSourceLaw
variable {d : ℕ}

def groups (stage : Fin d) (address : Address d) : Finset (Address d × Bool) :=
  {(address, false), (flipBit stage address, true)}

theorem groups_disjoint (stage : Fin d) :
    Pairwise (fun a b => Disjoint (groups stage a) (groups stage b)) := by
  classical
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro index ha hb
  simp only [groups, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h
  · exact hab (congrArg Prod.fst h)
  · exact Bool.false_ne_true (congrArg Prod.snd h)
  · exact Bool.false_ne_true (congrArg Prod.snd h).symm
  · have he := congrArg (flipBit stage) (congrArg Prod.fst h)
    simp only [flipBit_involutive] at he
    exact hab he

def merge (stage : Fin d) : ((Address d × Bool) → Measure ℝ) → Address d → Measure ℝ :=
  PoissonMergeFamily.merge (groups stage)

theorem merge_eq (stage : Fin d) (points : (Address d × Bool) → Measure ℝ) (address : Address d) :
    merge stage points address = points (address, false) + points (flipBit stage address, true) := by
  simp [merge, PoissonMergeFamily.merge, groups]

theorem measurable_merge (stage : Fin d) : Measurable (merge stage) :=
  PoissonMergeFamily.measurable_merge (groups stage)

theorem port_rates_add (rate : ℝ≥0) (p : unitInterval) :
    portRate rate p false + portRate rate p true = rate := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, portRate, PoissonColourCounts.routing_rate,
    QueueInput.portProbability, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem group_rate (stage : Fin d) (rate : ℝ≥0) (p : unitInterval) (address : Address d) :
    (∑ index ∈ groups stage address, portRate rate p index.2) = rate := by
  simp only [groups, Finset.sum_insert (by simp : (address, false) ∉ ({(flipBit stage address, true)} : Finset _)),
    Finset.sum_singleton]
  exact port_rates_add rate p

/-- Butterfly wiring merges disjoint port pairs, so the entire next
arrival level consists of independent Poisson sources of rate lambda. -/
theorem reference_joint_law (stage : Fin d) (rate : ℝ≥0) (p : unitInterval) :
    (Measure.infinitePi (fun index : Address d × Bool =>
      EquilibriumExponential.sourceLaw (portRate rate p index.2))).map (merge stage) =
      Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate) := by
  rw [show merge stage = PoissonMergeFamily.merge (groups stage) from rfl,
    PoissonMergeFamily.joint_law _ _ (groups_disjoint stage)]
  simp_rw [group_rate]

def arrivals (stage : Fin d) (rate : ℝ≥0) (p : unitInterval) (sources : LCFSRoutedLayer.Sample (Address d)) :
    Address d → Measure ℝ := merge stage (LCFSRoutedLayer.outputs (Address d) rate p sources)

theorem measurable_arrivals (stage : Fin d) (rate : ℝ≥0) (p : unitInterval) :
    Measurable (arrivals stage rate p) :=
  (measurable_merge stage).comp (LCFSRoutedLayer.measurable_outputs (Address d) rate p)

/-- Actual merged arrivals after converting the first level to LCFS,
on the original source/routing sample, have the original joint Poisson
boundary-source law. No departure independence premise is assumed. -/
theorem arrivals_joint_law (stage : Fin d) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (LCFSRoutedLayer.law (Address d) rate p).map (arrivals stage rate p) =
      Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate) := by
  change (LCFSRoutedLayer.law (Address d) rate p).map
    (merge stage ∘ LCFSRoutedLayer.outputs (Address d) rate p) = _
  rw [← Measure.map_map (measurable_merge stage) (LCFSRoutedLayer.measurable_outputs (Address d) rate p),
    LCFSRoutedLayer.output_joint_law (Address d) hr p hLoad, reference_joint_law]
end ButterflyQueues.ButterflyPoissonMerges
