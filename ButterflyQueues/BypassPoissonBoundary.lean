module
public import ButterflyQueues.PoissonClockFlow
public import ButterflyQueues.BypassStationaryState
public import ButterflyQueues.ButterflyPoissonMerges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PoissonClockFlow
open BilateralRenewal

abbrev Sample := {pair : Raw // Good pair}
def law (rate : NNReal) : Measure Sample :=
  FullMeasureSubtype.law (PoissonOriginCalibration.samplingLaw rate) {pair | Good pair}

theorem law_probability {rate : NNReal} (hr : 0 < rate) : IsProbabilityMeasure (law rate) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact FullMeasureSubtype.law_probability measurableSet_good (ae_good hr)

def shift (h : ℝ) : Sample → Sample :=
  FullMeasureSubtype.lift (s := {pair | Good pair}) (rawShift h) (fun pair hg => rawShift_good h pair hg)

theorem shift_preserving {rate : NNReal} (hr : 0 < rate) (h : ℝ) :
    MeasurePreserving (shift h) (law rate) (law rate) :=
  FullMeasureSubtype.lift_preserving measurableSet_good (ae_good hr)
    (rawShift h) (rawShift_preserving hr h) (fun pair hg => rawShift_good h pair hg)

theorem measurable_epoch (i : ℤ) :
    Measurable (fun sample : Sample => anchor sample.val.1 i - sample.val.2) :=
  (((measurable_anchor i).comp measurable_fst).sub measurable_snd).comp measurable_subtypeVal

def points (sample : Sample) : Measure ℝ := state sample.val

theorem points_preserving {rate : NNReal} (hr : 0 < rate) :
    MeasurePreserving points (law rate) (EquilibriumExponential.sourceLaw rate) :=
  (show MeasurePreserving state (PoissonOriginCalibration.samplingLaw rate)
    (EquilibriumExponential.sourceLaw rate) from
      ⟨measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩).comp
        (FullMeasureSubtype.inclusion_preserving measurableSet_good (ae_good hr))

theorem past_average {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ sample ∂law rate, ∀ i : ℤ, Tendsto
      (fun n : ℕ => (anchor sample.val.1 (i - (n : ℤ)) - sample.val.2) / (n : ℝ))
      atTop (𝓝 (-(rate : ℝ)⁻¹)) := by
  have hBase := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.anchor_past_average hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hBase
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ENNReal)
  have hSub := (FullMeasureSubtype.inclusion_preserving measurableSet_good (ae_good hr)).quasiMeasurePreserving.ae hScaled
  filter_upwards [hSub] with sample hp
  have hOne := BilateralRates.average_add (fun n : ℕ => anchor sample.val.1 (-(n : ℤ)))
    (-(rate : ℝ)⁻¹) hp 1
  have hPast : Tendsto (fun n : ℕ =>
      (anchor sample.val.1 (-1 - (n : ℤ)) - sample.val.2) / (n : ℝ)) atTop (𝓝 (-(rate : ℝ)⁻¹)) := by
    have hz : Tendsto (fun n : ℕ => sample.val.2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh := hOne.sub hz
    simp only [sub_zero] at hh
    rw [show (fun n : ℕ => (anchor sample.val.1 (-1 - (n : ℤ)) - sample.val.2) / (n : ℝ)) =
      (fun n : ℕ => anchor sample.val.1 (-1 - (n : ℤ)) / (n : ℝ) - sample.val.2 / (n : ℝ)) from
        funext (fun n => sub_div _ _ _)]
    apply hh.congr'
    exact Eventually.of_forall (fun n => by
      dsimp only
      rw [show -((n + 1 : ℕ) : ℤ) = -1 - (n : ℤ) by omega])
  exact BilateralRates.past_average _ (stream sample.val sample.property).ordered _ hPast

end ButterflyQueues.PoissonClockFlow

namespace ButterflyQueues.BypassPoissonBoundary
open Butterfly RoutedPoissonSourceLaw StationaryButterflyStep
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
abbrev Sample (d : ℕ) := (Address d × Bool) → PoissonClockFlow.Sample

theorem port_positive (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (port : Bool) :
    0 < portRate rate p port := by
  have he : (portRate rate p port : ℝ) = (rate : ℝ) * QueueInput.portProbability p port :=
    PoissonColourCounts.routing_rate _ _ _
  exact_mod_cast (he ▸ mul_pos (show 0 < (rate : ℝ) from hr)
    (FirstLevelDepartureStreams.port_positive p hp hp' port))

def law (d : ℕ) (rate : NNReal) (p : unitInterval) : Measure (Sample d) :=
  Measure.infinitePi (fun index => PoissonClockFlow.law (portRate rate p index.2))

theorem law_probability (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    IsProbabilityMeasure (law d rate p) := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (PoissonClockFlow.law (portRate rate p index.2)) :=
    fun index => PoissonClockFlow.law_probability (port_positive hr hp hp' index.2)
  unfold law
  infer_instance

def input (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    Input d (Sample d) (law d rate p) where
  output sample address port := PoissonClockFlow.stream (sample (address, port)).val (sample (address, port)).property
  measurable_time address port i := (PoissonClockFlow.measurable_epoch i).comp (measurable_pi_apply (address, port))
  timeShift h sample index := PoissonClockFlow.shift h (sample index)
  preserving h := by
    have : ∀ index : Address d × Bool, IsProbabilityMeasure (PoissonClockFlow.law (portRate rate p index.2)) :=
      fun index => PoissonClockFlow.law_probability (port_positive hr hp hp' index.2)
    refine ⟨measurable_pi_iff.mpr (fun index =>
      ((PoissonClockFlow.shift_preserving (port_positive hr hp hp' index.2) h).measurable).comp
        (measurable_pi_apply index)), ?_⟩
    rw [law, Measure.infinitePi_map_pi _ (fun index =>
      (PoissonClockFlow.shift_preserving (port_positive hr hp hp' index.2) h).measurable)]
    apply congrArg Measure.infinitePi
    funext index
    exact (PoissonClockFlow.shift_preserving (port_positive hr hp hp' index.2) h).map_eq
  offset h sample address port := PoissonClockFlow.offset h (sample (address, port)).val
  measurable_offset h address port := (PoissonClockFlow.measurable_offset h).comp
    (measurable_subtypeVal.comp (measurable_pi_apply (address, port)))
  covariance h sample address port i := PoissonClockFlow.epochs_shift h (sample (address, port)).val i

theorem rates (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᵐ sample ∂law d rate p, OutputRates (input d hr hp hp') rate p sample := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (PoissonClockFlow.law (portRate rate p index.2)) :=
    fun index => PoissonClockFlow.law_probability (port_positive hr hp hp' index.2)
  have hAll : ∀ᵐ sample ∂law d rate p, ∀ index : Address d × Bool, ∀ i : ℤ,
      Tendsto (fun n : ℕ =>
        (BilateralRenewal.anchor (sample index).val.1 (i - (n : ℤ)) - (sample index).val.2) / (n : ℝ))
        atTop (𝓝 (-(portRate rate p index.2 : ℝ)⁻¹)) := by
    rw [ae_all_iff]
    intro index
    exact (measurePreserving_eval_infinitePi
      (fun index : Address d × Bool => PoissonClockFlow.law (portRate rate p index.2)) index).quasiMeasurePreserving.ae
      (PoissonClockFlow.past_average (port_positive hr hp hp' index.2))
  filter_upwards [hAll] with sample hs
  intro address port i
  have he : (portRate rate p port : ℝ) = (rate : ℝ) * QueueInput.portProbability p port :=
    PoissonColourCounts.routing_rate _ _ _
  change Tendsto (fun n : ℕ =>
    (BilateralRenewal.anchor (sample (address, port)).val.1 (i - (n : ℤ)) -
      (sample (address, port)).val.2) / (n : ℝ)) _ _
  simpa only [he, mul_inv_rev, mul_comm] using hs (address, port) i

def layer (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    StationaryLayerClosure.Layer d rate p where
  Sample := Sample d
  measure := law d rate p
  probability := law_probability d hr hp hp'
  input := input d hr hp hp'
  rates := rates d hr hp hp'

/-- The queue at service level j>0 receives outputs along butterfly stage
j−1. At level zero the virtual split boundary can be wired by any bit;
the last bit is used here and the resulting external law is iid Poisson. -/
def incomingStage (serviceStage : Fin d) : Fin d :=
  if h : serviceStage.val = 0 then ⟨d - 1, by have := serviceStage.isLt; omega⟩
  else ⟨serviceStage.val - 1, by have := serviceStage.isLt; omega⟩

theorem incomingStage_val_of_pos (stage : Fin d) (h : 0 < stage.val) :
    (incomingStage stage).val = stage.val - 1 := by
  simp [incomingStage, Nat.ne_of_gt h]

def model (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : JointStationaryNetwork.StatefulLayer d rate p :=
  BypassJointStationaryNetwork.iterate hr hp hp' hLoad (List.ofFn (fun stage : Fin d => incomingStage stage))
    (BypassJointStationaryNetwork.source (layer d hr hp hp'))

/-- All d service levels are constructed under the diagonal load condition. -/
theorem model_length (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : (model d hr hp hp' hLoad).length = d := by
  rw [model, BypassJointStationaryNetwork.iterate_length]
  simp [BypassJointStationaryNetwork.source]

def ports (sample : Sample d) (index : Address d × Bool) : Measure ℝ :=
  PoissonClockFlow.points (sample index)

theorem measurable_ports : Measurable (@ports d) :=
  measurable_pi_iff.mpr (fun index =>
    (BilateralRenewal.measurable_state.comp measurable_subtypeVal).comp (measurable_pi_apply index))

theorem ports_joint_law (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    (law d rate p).map ports = Measure.infinitePi
      (fun index : Address d × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (PoissonClockFlow.law (portRate rate p index.2)) :=
    fun index => PoissonClockFlow.law_probability (port_positive hr hp hp' index.2)
  have hm : Measurable PoissonClockFlow.points := BilateralRenewal.measurable_state.comp measurable_subtypeVal
  change (Measure.infinitePi _).map (fun sample index => PoissonClockFlow.points (sample index)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => hm)]
  exact congrArg Measure.infinitePi (funext (fun index =>
    (PoissonClockFlow.points_preserving (port_positive hr hp hp' index.2)).map_eq))

/-- The boundary is a concrete family of independent external Poisson
sources. Its two virtual predecessor ports are merely a Poisson split. -/
theorem external_joint_law (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (stage : Fin d) :
    (law d rate p).map (fun sample => ButterflyPoissonMerges.merge stage (ports sample)) =
      Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate) := by
  change (law d rate p).map (ButterflyPoissonMerges.merge stage ∘ ports) = _
  rw [← Measure.map_map (ButterflyPoissonMerges.measurable_merge stage) measurable_ports,
    ports_joint_law d hr hp hp', ButterflyPoissonMerges.reference_joint_law]

theorem external_eq (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (stage : Fin d) (sample : Sample d) (address : Address d) :
    TwoSidedMerge.countingMeasure (merged (input d hr hp hp') stage sample address) =
      ButterflyPoissonMerges.merge stage (ports sample) address := by
  rw [merged_countingMeasure, ButterflyPoissonMerges.merge_eq]
  rfl

theorem model_stationary (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (t : ℝ) :
    IdentDistrib ((model d hr hp hp' hLoad).state t) ((model d hr hp hp' hLoad).state 0)
      (model d hr hp hp' hLoad).base.measure (model d hr hp hp' hLoad).base.measure :=
  JointStationaryNetwork.state_identDistrib _ t

theorem model_straight_zero (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (t : ℝ) (sample : (model d hr hp hp' hLoad).base.Sample)
    (level : ℕ) (address : Address d) :
    (model d hr hp hp' hLoad).state t sample level (address, false) = 0 :=
  BypassJointStationaryNetwork.iterate_straight_zero hr hp hp' hLoad _ _
    (fun _ _ _ _ => rfl) t sample level address

end ButterflyQueues.BypassPoissonBoundary
