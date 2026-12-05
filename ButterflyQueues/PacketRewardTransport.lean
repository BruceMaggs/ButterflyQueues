module
public import ButterflyQueues.StationaryPacketImage
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PacketRewardTransport
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

theorem image_reward_rebase (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → ℝ × E) (hf : Measurable f)
    (shift : ℝ → Ω → Ω) (hPreserving : ∀ h, MeasurePreserving (shift h) P P)
    (hSource : ∀ h sample, process.events (shift h sample) =
      (process.events sample).map (MarkedCampbell.translate h))
    (hCovariance : ∀ h sample packet, f (shift h sample, MarkedCampbell.translate h packet) =
      StationaryMarkedTransport.translate h (f (sample, packet)))
    (hBirth : ∀ sample packet, (f (sample, packet)).1 = packet.1)
    (offset : E → ℝ) (hOffset : Measurable offset)
    (reward : E → ENNReal) (hReward : Measurable reward) :
    (∫⁻ sample, ∫⁻ packet, (Set.Ioc (0 : ℝ) 1).indicator
      (fun _ => reward (f (sample, packet)).2)
      (packet.1 + offset (f (sample, packet)).2) ∂process.events sample ∂P) =
    ∫⁻ sample, ∫⁻ packet, (Set.Ioc (0 : ℝ) 1).indicator
      (fun _ => reward (f (sample, packet)).2) packet.1 ∂process.events sample ∂P := by
  let K := StationaryPacketImage.image process f hf
  let M := P.bind K
  have hStationary (h : ℝ) : M.map (StationaryMarkedTransport.translate h) = M := by
    change (P.bind K).map (StationaryMarkedTransport.translate h) = P.bind K
    rw [Measure.map_bind K.aemeasurable
      (StationaryMarkedTransport.measurable_translate h).aemeasurable]
    exact congrArg Measure.join
      (StationaryPacketImage.image_stationary process f hf shift hPreserving hSource hCovariance h).map_eq
  letI : IsFiniteMeasureOnCompacts (M.map Prod.fst) :=
    StationaryPacketImage.image_finite_time process f hf hBirth
  let oldReward : ℝ × E → ENNReal := fun event =>
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => reward event.2) event.1
  let newReward : ℝ × E → ENNReal := fun event =>
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => reward event.2) (event.1 + offset event.2)
  have hOld : Measurable oldReward :=
    (hReward.comp measurable_snd).indicator (measurableSet_Ioc.preimage measurable_fst)
  have hNew : Measurable newReward :=
    (hReward.comp measurable_snd).indicator
      (measurableSet_Ioc.preimage (measurable_fst.add (hOffset.comp measurable_snd)))
  have hIntegral (g : ℝ × E → ENNReal) (hg : Measurable g) :
      (∫⁻ event, g event ∂M) =
        ∫⁻ sample, ∫⁻ packet, g (f (sample, packet)) ∂process.events sample ∂P := by
    change (∫⁻ event, g event ∂(P.bind K)) = _
    rw [Measure.lintegral_bind K.aemeasurable hg.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [StationaryPacketImage.image_ae process f hf] with sample hSample
    change K sample = _ at hSample
    rw [hSample]
    exact lintegral_map hg (show Measurable (fun packet => f (sample, packet)) from
      hf.comp measurable_prodMk_left)
  have hTransport := StationaryMarkedTransport.unit_reward_rebase M hStationary offset hOffset reward hReward
  change (∫⁻ event, newReward event ∂M) = ∫⁻ event, oldReward event ∂M at hTransport
  rw [hIntegral newReward hNew, hIntegral oldReward hOld] at hTransport
  simpa only [newReward, oldReward, hBirth] using hTransport
end ButterflyQueues.PacketRewardTransport