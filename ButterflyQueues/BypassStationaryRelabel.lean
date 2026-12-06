module
public import ButterflyQueues.BypassPoissonBoundary
public import ButterflyQueues.ButterflyAddressTranslation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassStationaryRelabel
open Butterfly StationaryButterflyStep JointStationaryNetwork
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

/-- A change of row labels preserves both the stationary driving streams
and the complete queue history. No independence of queue states is assumed. -/
structure Relabel (old new : StatefulLayer d rate p) (e : Address d ≃ Address d) where
  map : old.base.Sample → new.base.Sample
  preserving : MeasurePreserving map old.base.measure new.base.measure
  length_eq : new.length = old.length
  output : ∀ sample v port i,
    (new.base.input.output (map sample) (e v) port).time i =
      (old.base.input.output sample v port).time i
  state : ∀ t sample level v port,
    new.state t (map sample) level (e v, port) = old.state t sample level (v, port)

theorem stream_ext {a b : TwoSidedMerge.Stream} (h : a.time = b.time) : a = b := by
  cases a
  cases b
  cases h
  rfl

def rows (e : Address d ≃ Address d) {E : Type*} (sample : Address d → E) : Address d → E :=
  fun v => sample (e.symm v)

theorem rows_preserving (e : Address d ≃ Address d) {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (rows e) (Measure.infinitePi (fun _ : Address d => ν))
      (Measure.infinitePi (fun _ : Address d => ν)) :=
  ⟨measurable_pi_iff.mpr (fun v => measurable_pi_apply (e.symm v)),
    Measure.map_infinitePi_infinitePi_of_inj e.symm.injective⟩

def boundaryMap (e : Address d ≃ Address d) (sample : BypassPoissonBoundary.Sample d) :
    BypassPoissonBoundary.Sample d := fun index => sample (e.symm index.1, index.2)

theorem boundary_preserving (e : Address d ≃ Address d)
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    MeasurePreserving (boundaryMap e) (BypassPoissonBoundary.law d rate p)
      (BypassPoissonBoundary.law d rate p) := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure
      (PoissonClockFlow.law (RoutedPoissonSourceLaw.portRate rate p index.2)) :=
    fun index => PoissonClockFlow.law_probability (BypassPoissonBoundary.port_positive hr hp hp' index.2)
  refine ⟨measurable_pi_iff.mpr (fun index => measurable_pi_apply (e.symm index.1, index.2)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun index : Address d × Bool => PoissonClockFlow.law (RoutedPoissonSourceLaw.portRate rate p index.2))
    (f := fun index : Address d × Bool => (e.symm index.1, index.2))
    (fun a b h => by
      have hh : e.symm a.1 = e.symm b.1 ∧ a.2 = b.2 := Prod.mk.inj h
      exact Prod.ext (e.symm.injective hh.1) hh.2)

def source (e : Address d ≃ Address d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    Relabel (BypassJointStationaryNetwork.source (BypassPoissonBoundary.layer d hr hp hp'))
      (BypassJointStationaryNetwork.source (BypassPoissonBoundary.layer d hr hp hp')) e where
  map := boundaryMap e
  preserving := boundary_preserving e hr hp hp'
  length_eq := rfl
  output sample v port i := by simp [boundaryMap, BypassJointStationaryNetwork.source,
    BypassPoissonBoundary.layer, BypassPoissonBoundary.input]
  state _ _ _ _ _ := rfl

variable {old new : StatefulLayer d rate p} {e : Address d ≃ Address d}

def rawMap (R : Relabel old new e) (pair : Sample d old.base.Sample) : Sample d new.base.Sample :=
  (R.map pair.1, rows e pair.2)

theorem raw_preserving (R : Relabel old new e) :
    MeasurePreserving (rawMap R) (sampleLaw p old.base.measure) (sampleLaw p new.base.measure) :=
  R.preserving.prod (rows_preserving e (QueueInput.inputLaw (bernoulliMeasure true false p)))

theorem merged_eq (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v)) (sample : old.base.Sample) (v : Address d) :
    merged new.base.input s' (R.map sample) (e v) = merged old.base.input s sample v := by
  have hl := stream_ext (funext (R.output sample v false))
  have hh := stream_ext (funext (R.output sample (flipBit s v) true))
  rw [hFlip] at hh
  exact congrArg₂ TwoSidedMerge.pointedMerge hl hh

theorem queueArrival_eq (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (pair : Sample d old.base.Sample) (v : Address d) (port : Bool) :
    BypassStationaryLayer.queueArrival new.base.input s' (rawMap R pair) (e v) port =
      BypassStationaryLayer.queueArrival old.base.input s pair v port := by
  unfold BypassStationaryLayer.queueArrival rawMap rows
  simp only [Equiv.symm_apply_apply, merged_eq R hFlip]

theorem increment_eq (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (pair : Sample d old.base.Sample) (v : Address d) :
    increment new.base.input s' true (rawMap R pair) (e v) =
      increment old.base.input s true pair v := by
  unfold increment rawMap rows
  simp only [Equiv.symm_apply_apply, merged_eq R hFlip]

theorem good (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (pair : Sample d old.base.Sample) (hg : BypassStationaryLayer.Good old.base.input s pair) :
    BypassStationaryLayer.Good new.base.input s' (rawMap R pair) := by
  constructor
  · intro v port
    exact hg.1 (e.symm v) port
  · intro v i
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [increment_eq R hFlip]
    exact hg.2 v i

def goodMap (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (pair : BypassStationaryLayer.GoodSample old.base.input s) :
    BypassStationaryLayer.GoodSample new.base.input s' :=
  ⟨rawMap R pair.val, good R hFlip pair.val pair.property⟩

theorem good_preserving (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    MeasurePreserving (goodMap R hFlip) (BypassStationaryLayer.law old.base.input s p)
      (BypassStationaryLayer.law new.base.input s' p) := by
  have hi := FullMeasureSubtype.inclusion_preserving
    (BypassStationaryLayer.measurableSet_good old.base.input s)
    (BypassStationaryLayer.ae_good old.base.input s hr p hp hp' hLoad old.base.rates)
  have hj := FullMeasureSubtype.inclusion_preserving
    (BypassStationaryLayer.measurableSet_good new.base.input s')
    (BypassStationaryLayer.ae_good new.base.input s' hr p hp hp' hLoad new.base.rates)
  have hm : Measurable (goodMap R hFlip) :=
    ((raw_preserving R).measurable.comp measurable_subtypeVal).subtype_mk
  refine ⟨hm, ?_⟩
  apply (MeasurableEmbedding.subtypeVal (BypassStationaryLayer.measurableSet_good new.base.input s')).map_injective
  calc
    _ = Measure.map (Subtype.val ∘ goodMap R hFlip) (BypassStationaryLayer.law old.base.input s p) :=
      Measure.map_map measurable_subtypeVal hm
    _ = sampleLaw p new.base.measure := ((raw_preserving R).comp hi).map_eq
    _ = _ := hj.map_eq.symm

theorem indexedOutput_eq (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (pair : Sample d old.base.Sample) (v : Address d) (port : Bool) :
    BypassStationaryLayer.indexedOutput new.base.input s' (rawMap R pair) (e v) port =
      BypassStationaryLayer.indexedOutput old.base.input s pair v port := by
  cases port
  · exact queueArrival_eq R hFlip pair v false
  · unfold BypassStationaryLayer.indexedOutput StationaryButterflyStep.indexedOutput rawMap rows
    simp only [ite_true, Equiv.symm_apply_apply, merged_eq R hFlip]

def next (R : Relabel old new e) {s s' : Fin d}
    (hFlip : ∀ v, e (flipBit s v) = flipBit s' (e v))
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    Relabel (BypassJointStationaryNetwork.next hr hp hp' hLoad old s)
      (BypassJointStationaryNetwork.next hr hp hp' hLoad new s') e where
  map := goodMap R hFlip
  preserving := good_preserving R hFlip hr hp hp' hLoad
  length_eq := congrArg (fun n => n + 1) R.length_eq
  output sample v port i := by
    change (BypassStationaryLayer.regularOutput new.base.input s' (goodMap R hFlip sample) (e v) port).time i =
      (BypassStationaryLayer.regularOutput old.base.input s sample v port).time i
    simp only [BypassStationaryLayer.regularOutput_time]
    exact congrFun (indexedOutput_eq R hFlip sample.val v port) i
  state t sample level v port := by
    change (if level = new.length then _ else _) = (if level = old.length then _ else _)
    rw [R.length_eq]
    by_cases hl : level = old.length
    · simp only [ite_eq_left hl]
      unfold BypassStationaryLayer.queueWorkload
      exact congrArg₂ (fun a b => TailCoupling.bilateralWorkload a b t)
        (queueArrival_eq R hFlip sample.val v port) (indexedOutput_eq R hFlip sample.val v port)
    · simp only [ite_eq_right hl]
      exact R.state t sample.val.1 level v port

def iterate (σ : Fin d → Fin d)
    (hFlip : ∀ s v, e (flipBit s v) = flipBit (σ s) (e v))
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    (stages : List (Fin d)) → {old new : StatefulLayer d rate p} → Relabel old new e →
      Relabel (BypassJointStationaryNetwork.iterate hr hp hp' hLoad stages old)
        (BypassJointStationaryNetwork.iterate hr hp hp' hLoad (stages.map σ) new) e
  | [], _, _, R => R
  | s :: stages, _, _, R => iterate σ hFlip hr hp hp' hLoad stages
      (next R (hFlip s) hr hp hp' hLoad)

def prefixPopulation (n : ℕ) (state : History d) : ENNReal :=
  ∑ level : Fin n, ∑ v : Address d, FifoPopulationAccounting.countOfWork (state level.val (v, true))

theorem measurable_prefixPopulation (n : ℕ) : Measurable (@prefixPopulation d n) := by
  exact Finset.measurable_sum _ (fun level _ => Finset.measurable_sum _ (fun v _ =>
    FifoPopulationAccounting.measurable_countOfWork.comp
      ((measurable_pi_apply (v, true)).comp (measurable_pi_apply level.val))))

theorem prefixPopulation_eq (R : Relabel old new e) (n : ℕ) (t : ℝ) (sample : old.base.Sample) :
    prefixPopulation n (new.state t (R.map sample)) = prefixPopulation n (old.state t sample) := by
  apply Finset.sum_congr rfl
  intro level _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro v _
  rw [R.state]

theorem prefix_mean_eq (R : Relabel old new e) (n : ℕ) (t : ℝ) :
    (∫⁻ sample, prefixPopulation n (new.state t sample) ∂new.base.measure) =
      ∫⁻ sample, prefixPopulation n (old.state t sample) ∂old.base.measure := by
  have hm : Measurable (fun sample => prefixPopulation n (new.state t sample)) :=
    (measurable_prefixPopulation n).comp (measurable_state new t)
  exact (R.preserving.lintegral_comp hm).symm.trans (lintegral_congr (prefixPopulation_eq R n t))

theorem queue_mean_eq (R : Relabel old new e) (level : ℕ) (v : Address d) (t : ℝ) :
    (∫⁻ sample, FifoPopulationAccounting.countOfWork (new.state t sample level (e v, true))
      ∂new.base.measure) =
    ∫⁻ sample, FifoPopulationAccounting.countOfWork (old.state t sample level (v, true))
      ∂old.base.measure := by
  have hm : Measurable (fun sample => FifoPopulationAccounting.countOfWork
      (new.state t sample level (e v, true))) :=
    FifoPopulationAccounting.measurable_countOfWork.comp (new.measurable_state t level (e v, true))
  exact (R.preserving.lintegral_comp hm).symm.trans (lintegral_congr
    (fun sample => congrArg FifoPopulationAccounting.countOfWork (R.state t sample level v true)))

def translation (c : Address d) : Address d ≃ Address d :=
  (ButterflyAddressTranslation.involutive c).toPerm

def translateModel (c : Address d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    Relabel (BypassPoissonBoundary.model d hr hp hp' hLoad)
      (BypassPoissonBoundary.model d hr hp hp' hLoad) (translation c) := by
  have R := iterate (e := translation c) id
    (fun s v => ButterflyAddressTranslation.flip_commute c v s)
    hr hp hp' hLoad (List.ofFn (fun stage : Fin d => BypassPoissonBoundary.incomingStage stage))
    (source (translation c) hr hp hp')
  simpa only [BypassPoissonBoundary.model, List.map_id_fun, List.map_id] using R

/-- Every row has the same stationary diagonal-queue mean at a fixed
service level, even though the queue states can be dependent. -/
theorem model_queue_means_equal (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (level : ℕ) (v w : Address d) (t : ℝ) :
    (∫⁻ sample, FifoPopulationAccounting.countOfWork
      ((BypassPoissonBoundary.model d hr hp hp' hLoad).state t sample level (w, true))
      ∂(BypassPoissonBoundary.model d hr hp hp' hLoad).base.measure) =
    ∫⁻ sample, FifoPopulationAccounting.countOfWork
      ((BypassPoissonBoundary.model d hr hp hp' hLoad).state t sample level (v, true))
      ∂(BypassPoissonBoundary.model d hr hp hp' hLoad).base.measure := by
  have hh := queue_mean_eq
    (translateModel (fun i => Bool.xor (v i) (w i)) hr hp hp' hLoad) level v t
  have he : translation (fun i => Bool.xor (v i) (w i)) v = w :=
    ButterflyAddressTranslation.transitive v w
  rwa [he] at hh

end ButterflyQueues.BypassStationaryRelabel
