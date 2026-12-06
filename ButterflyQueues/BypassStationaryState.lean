module
public import ButterflyQueues.BypassStationaryLayer
public import ButterflyQueues.JointStationaryNetwork
public import ButterflyQueues.RoutedFifoBoundedRecursion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassStationaryLayer
open Butterfly StationaryButterflyStep
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def queueWorkload (input : Input d Ω μ) (stage : Fin d) (pair : GoodSample input stage)
    (t : ℝ) (q : Address d × Bool) : ENNReal :=
  TailCoupling.bilateralWorkload (queueArrival input stage pair.val q.1 q.2)
    (indexedOutput input stage pair.val q.1 q.2) t

theorem measurable_queueWorkload (input : Input d Ω μ) (stage : Fin d) (t : ℝ) (q : Address d × Bool) :
    Measurable (fun pair => queueWorkload input stage pair t q) :=
  TailCoupling.measurable_bilateralWorkload _ _
    (fun i => (measurable_queueArrival input stage q.1 q.2 i).comp measurable_subtypeVal)
    (fun i => (measurable_indexedOutput input stage q.1 q.2 i).comp measurable_subtypeVal) t

theorem straight_workload_zero (input : Input d Ω μ) (stage : Fin d) (pair : GoodSample input stage)
    (t : ℝ) (address : Address d) : queueWorkload input stage pair t (address, false) = 0 := by
  simp only [queueWorkload, TailCoupling.bilateralWorkload, indexedOutput,
    Bool.false_eq_true, ite_false]
  apply le_antisymm ?_ bot_le
  apply iSup_le
  intro i
  split_ifs with h
  · exact (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h)).le
  · exact le_rfl

theorem queueWorkload_ne_top (input : Input d Ω μ) (stage : Fin d) (pair : GoodSample input stage)
    (t : ℝ) (q : Address d × Bool) : queueWorkload input stage pair t q ≠ ⊤ := by
  let hArrival := BilateralSelection.selectedStream (merged input stage pair.val.1 q.1)
    (pair.val.2 q.1) q.2 (pair.property.1 q.1 q.2)
  have hd : Monotone (indexedOutput input stage pair.val q.1 q.2) := by
    intro i j hij
    simpa only [regularOutput_time] using (regularOutput input stage pair q.1 q.2).ordered hij
  change TailCoupling.bilateralWorkload
    (fun i => (merged input stage pair.val.1 q.1).time (BilateralSelection.index (pair.val.2 q.1) q.2 i))
    (indexedOutput input stage pair.val q.1 q.2) t ≠ ⊤
  exact TailCoupling.bilateralWorkload_ne_top hArrival _ hd t

theorem queueWorkload_covariance (input : Input d Ω μ) (stage : Fin d) (h t : ℝ)
    (pair : GoodSample input stage) (q : Address d × Bool) :
    queueWorkload input stage (shift input stage h pair) (t + h) q = queueWorkload input stage pair t q := by
  have hA : queueArrival input stage (shift input stage h pair).val q.1 q.2 =
      fun i => queueArrival input stage pair.val q.1 q.2 (i + outputOffset input stage h pair.val q.1 q.2) + h :=
    funext (queueArrival_covariance input stage h pair.val q.1 q.2 (pair.property.1 q.1 q.2))
  have hD : indexedOutput input stage (shift input stage h pair).val q.1 q.2 =
      fun i => indexedOutput input stage pair.val q.1 q.2 (i + outputOffset input stage h pair.val q.1 q.2) + h :=
    funext (indexedOutput_covariance input stage h pair.val q.1 q.2 (pair.property.1 q.1 q.2))
  dsimp only [queueWorkload]
  rw [hA, hD]
  exact TailCoupling.bilateralWorkload_covariance _ _ _ h t

/-- The diagonal output is the ordinary unit-service FIFO queue on its
selected arrival sequence; this is proved from the aggregate workload. -/
theorem diagonal_fifo_recursion (input : Input d Ω μ) (stage : Fin d) (pair : GoodSample input stage)
    (address : Address d) (i : ℤ) :
    indexedOutput input stage pair.val address true (i + 1) =
      max (queueArrival input stage pair.val address true (i + 1))
        (indexedOutput input stage pair.val address true i) + 1 := by
  exact RoutedFifo.selectedDeparture_recursion_of_bounded _ _ true
    (merged input stage pair.val.1 address).ordered (pair.property.2 address)
    (pair.property.1 address true) i

end ButterflyQueues.BypassStationaryLayer

namespace ButterflyQueues.BypassJointStationaryNetwork
open Butterfly StationaryLayerClosure JointStationaryNetwork
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

/-- A stationary source boundary carries no queue history. -/
def source (boundary : Layer d rate p) : StatefulLayer d rate p where
  base := boundary
  length := 0
  state _ _ _ _ := 0
  measurable_state _ _ _ := measurable_const
  covariance _ _ _ := rfl
  finite_state := Eventually.of_forall (fun _ _ _ => ENNReal.zero_ne_top)

def projection (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : Layer d rate p) (stage : Fin d) :
    (BypassStationaryLayer.next hr hp hp' hLoad old stage).Sample → old.Sample := fun pair => pair.val.1

theorem projection_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : Layer d rate p) (stage : Fin d) :
    MeasurePreserving (projection hr hp hp' hLoad old stage)
      (BypassStationaryLayer.next hr hp hp' hLoad old stage).measure old.measure := by
  have hf := BypassStationaryLayer.ae_good old.input stage hr p hp hp' hLoad old.rates
  exact (measurePreserving_fst (μ := old.measure)
    (ν := QueueInput.routingInputLaw (Address d) p)).comp
      (FullMeasureSubtype.inclusion_preserving (BypassStationaryLayer.measurableSet_good old.input stage) hf)

/-- Joint stationary queue states, including all previous levels, under
one common real-time shift. Every straight queue has zero workload. -/
def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : StatefulLayer d rate p) (stage : Fin d) :
    StatefulLayer d rate p where
  base := BypassStationaryLayer.next hr hp hp' hLoad old.base stage
  length := old.length + 1
  state t sample level q := if level = old.length then
    BypassStationaryLayer.queueWorkload old.base.input stage sample t q
    else old.state t (projection hr hp hp' hLoad old.base stage sample) level q
  measurable_state t level q := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact BypassStationaryLayer.measurable_queueWorkload old.base.input stage t q
    · simp only [ite_eq_right he]
      exact (old.measurable_state t level q).comp
        (projection_preserving hr hp hp' hLoad old.base stage).measurable
  covariance h t sample := by
    funext level q
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact BypassStationaryLayer.queueWorkload_covariance old.base.input stage h t sample q
    · simp only [ite_eq_right he]
      exact congrFun (congrFun (old.covariance h t _) level) q
  finite_state := by
    have hOld := (projection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae old.finite_state
    filter_upwards [hOld] with sample hs
    intro level q
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact BypassStationaryLayer.queueWorkload_ne_top old.base.input stage sample 0 q
    · simp only [ite_eq_right he]
      exact hs level q

def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : List (Fin d) → StatefulLayer d rate p → StatefulLayer d rate p
  | [], old => old
  | stage :: stages, old => iterate hr hp hp' hLoad stages (next hr hp hp' hLoad old stage)

theorem iterate_length (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (stages : List (Fin d)) (old : StatefulLayer d rate p) :
    (iterate hr hp hp' hLoad stages old).length = old.length + stages.length := by
  induction stages generalizing old with
  | nil => simp [iterate]
  | cons stage stages ih =>
    rw [iterate, ih]
    change old.length + 1 + stages.length = old.length + (stage :: stages).length
    simp only [List.length_cons]
    omega

theorem iterate_straight_zero (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (stages : List (Fin d)) (old : StatefulLayer d rate p)
    (hZero : ∀ t sample level address, old.state t sample level (address, false) = 0) :
    ∀ t sample level address,
      (iterate hr hp hp' hLoad stages old).state t sample level (address, false) = 0 := by
  induction stages generalizing old with
  | nil => exact hZero
  | cons stage stages ih =>
    apply ih
    intro t sample level address
    change (if level = old.length then _ else _) = 0
    split_ifs with he
    · exact BypassStationaryLayer.straight_workload_zero old.base.input stage sample t address
    · exact hZero t _ level address

end ButterflyQueues.BypassJointStationaryNetwork
