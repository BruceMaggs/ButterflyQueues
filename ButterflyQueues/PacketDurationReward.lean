module
public import ButterflyQueues.MeasureCampbell
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PacketDurationReward

def unitReward (packet : LittleLaw.PacketMark) : ENNReal :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (packet.2 : ENNReal)) packet.1

theorem measurable_unitReward : Measurable unitReward := by
  exact ((measurable_coe_nnreal_ennreal.comp measurable_snd).indicator
    (measurableSet_Ioc.preimage measurable_fst))

theorem unitReward_time_integral (duration : NNReal) :
    (∫⁻ arrival : ℝ, unitReward (arrival, duration)) = (duration : ENNReal) := by
  change (∫⁻ arrival : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
    (fun _ => (duration : ENNReal)) arrival) = _
  rw [lintegral_indicator measurableSet_Ioc]
  simp

theorem unitReward_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (process : MeasureCampbell.Process Ω μ) :
    (∫⁻ sample, ∫⁻ packet, unitReward packet ∂process.events sample ∂μ) =
      process.rate * process.meanDelay := by
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [process.campbell unitReward measurable_unitReward]
  have hSwap := lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := process.palmDuration)
    (f := fun arrival duration => unitReward (arrival, duration)) measurable_unitReward.aemeasurable
  rw [hSwap]
  simp only [unitReward_time_integral, MeasureCampbell.Process.meanDelay]

theorem unitReward_eq_population {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (process : MeasureCampbell.Process Ω μ) :
    (∫⁻ sample, ∫⁻ packet, unitReward packet ∂process.events sample ∂μ) =
      ∫⁻ sample, StationaryPacketHistory.population (process.events sample) 0 ∂μ := by
  rw [unitReward_mean, process.little_law]
end ButterflyQueues.PacketDurationReward