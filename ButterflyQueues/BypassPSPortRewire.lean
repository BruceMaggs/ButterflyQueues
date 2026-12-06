module
public import ButterflyQueues.BypassPSBoundaryCoupling
public import ButterflyQueues.BypassFirstPopulationConversion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassPSPortRewire
open Butterfly
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

def index (stage : Fin d) (q : Address d × Bool) : Address d × Bool :=
  (if q.2 then flipBit stage q.1 else q.1, q.2)

theorem index_involutive (stage : Fin d) : Function.Involutive (index stage) := by
  rintro ⟨v, port⟩
  cases port
  · rfl
  · exact congrArg (fun w => (w, true)) (flipBit_involutive stage v)

def rewire (stage : Fin d) (sample : BypassPSLayer.Sample (Address d)) : BypassPSLayer.Sample (Address d) :=
  fun q => sample (index stage q)

theorem rewire_involutive (stage : Fin d) : Function.Involutive (rewire stage) := by
  intro sample
  funext q
  exact congrArg sample (index_involutive stage q)

theorem preserving (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) :
    MeasurePreserving (rewire stage) (BypassPSLayer.law (Address d) rate p)
      (BypassPSLayer.law (Address d) rate p) := by
  have : ∀ q : Address d × Bool, IsProbabilityMeasure (BypassPSLayer.portLaw rate p q.2) :=
    fun q => BypassPSLayer.portLaw_probability rate p hLoad q.2
  refine ⟨measurable_pi_iff.mpr (fun q => measurable_pi_apply (index stage q)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun q : Address d × Bool => BypassPSLayer.portLaw rate p q.2)
    (f := index stage) (index_involutive stage).injective

@[simp] theorem false_apply (stage : Fin d) (sample : BypassPSLayer.Sample (Address d)) (v : Address d) :
    rewire stage sample (v, false) = sample (v, false) := rfl

@[simp] theorem true_apply (stage : Fin d) (sample : BypassPSLayer.Sample (Address d)) (v : Address d) :
    rewire stage sample (v, true) = sample (flipBit stage v, true) := rfl

theorem firstPS_eq (stage : Fin d) (sample : BypassPSLayer.Sample (Address d)) (t : ℝ) :
    BypassFirstPopulationConversion.firstPS (rewire stage sample) t =
      BypassFirstPopulationConversion.firstPS sample t := by
  let e : Address d ≃ Address d :=
    (show Function.Involutive (flipBit stage) from flipBit_involutive stage).toPerm
  simp only [BypassFirstPopulationConversion.firstPS, true_apply]
  exact Equiv.sum_comp e (fun v => ((PSJointQueue.pathState t (sample (v, true))).length : ENNReal))

theorem firstFIFO_eq (stage : Fin d) (sample : BypassPSLayer.Sample (Address d)) (t : ℝ) :
    BypassFirstPopulationConversion.firstFIFO (rewire stage sample) t =
      BypassFirstPopulationConversion.firstFIFO sample t := by
  let e : Address d ≃ Address d :=
    (show Function.Involutive (flipBit stage) from flipBit_involutive stage).toPerm
  simp only [BypassFirstPopulationConversion.firstFIFO, true_apply]
  exact Equiv.sum_comp e (fun v => FifoPopulationAccounting.population
    (PSStationaryTails.arrival (sample (v, true))) t)

/-- The actual PS-fed tail, after the boundary's port permutation, has
exactly the `late` input sequence used in the population comparison. -/
theorem nextInput_eq (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (stage : Fin d)
    (sample : BypassPSLayer.Sample (Address d)) (v : Address d) :
    BypassFiniteStationaryCoupling.nextInput (BypassPSBoundaryCoupling.source hr hp hp' hLoad)
      stage (rewire stage sample) v = BypassFirstPopulationConversion.late sample v := by
  change mergeArrivals (PSStationaryTails.arrival (rewire stage sample (v, false)))
    (PSStationaryTails.replay (rewire stage sample (flipBit stage v, true))) = _
  rw [false_apply, true_apply, flipBit_involutive]
  rfl

end ButterflyQueues.BypassPSPortRewire
