module
public import ButterflyQueues.SFinitePacketKernel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.StationaryPacketImage
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

def image (process : MeasureCampbell.Process Ω P) (f : Ω × LittleLaw.PacketMark → ℝ × E)
    (hf : Measurable f) : Kernel Ω (ℝ × E) :=
  SFinitePacketKernel.mapped (SFinitePacketKernel.version P process) f hf

theorem image_ae (process : MeasureCampbell.Process Ω P) (f : Ω × LittleLaw.PacketMark → ℝ × E)
    (hf : Measurable f) :
    image process f hf =ᵐ[P] (fun sample => (process.events sample).map (fun packet => f (sample, packet))) :=
  SFinitePacketKernel.mapped_version_ae P process f hf

theorem image_covariance_ae (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → ℝ × E) (hf : Measurable f)
    (shift : ℝ → Ω → Ω) (hPreserving : ∀ h, MeasurePreserving (shift h) P P)
    (hSource : ∀ h sample, process.events (shift h sample) =
      (process.events sample).map (MarkedCampbell.translate h))
    (hCovariance : ∀ h sample packet, f (shift h sample, MarkedCampbell.translate h packet) =
      StationaryMarkedTransport.translate h (f (sample, packet))) (h : ℝ) :
    ∀ᵐ sample ∂P, image process f hf (shift h sample) =
      (image process f hf sample).map (StationaryMarkedTransport.translate h) := by
  have hAE := image_ae process f hf
  filter_upwards [(hPreserving h).quasiMeasurePreserving.ae hAE, hAE] with sample hShift hSample
  rw [hShift, hSample, hSource]
  have hfOld : Measurable (fun packet => f (sample, packet)) := hf.comp measurable_prodMk_left
  have hfNew : Measurable (fun packet => f (shift h sample, packet)) := hf.comp measurable_prodMk_left
  rw [Measure.map_map hfNew (MarkedCampbell.measurable_translate h),
    Measure.map_map (StationaryMarkedTransport.measurable_translate h) hfOld]
  apply congrArg (fun g => (process.events sample).map g)
  funext packet
  exact hCovariance h sample packet

theorem image_stationary (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → ℝ × E) (hf : Measurable f)
    (shift : ℝ → Ω → Ω) (hPreserving : ∀ h, MeasurePreserving (shift h) P P)
    (hSource : ∀ h sample, process.events (shift h sample) =
      (process.events sample).map (MarkedCampbell.translate h))
    (hCovariance : ∀ h sample packet, f (shift h sample, MarkedCampbell.translate h packet) =
      StationaryMarkedTransport.translate h (f (sample, packet))) (h : ℝ) :
    IdentDistrib (fun sample => (image process f hf sample).map (StationaryMarkedTransport.translate h))
      (image process f hf) P P := by
  have hm := (image process f hf).measurable
  refine ⟨((Measure.measurable_map _ (StationaryMarkedTransport.measurable_translate h)).comp hm).aemeasurable,
    hm.aemeasurable, ?_⟩
  calc
    _ = P.map ((image process f hf) ∘ shift h) :=
      Measure.map_congr ((image_covariance_ae process f hf shift hPreserving hSource hCovariance h).mono (fun _ hx => hx.symm))
    _ = _ := by rw [← Measure.map_map hm (hPreserving h).measurable, (hPreserving h).map_eq]

theorem image_time_intensity (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → ℝ × E) (hf : Measurable f)
    (hBirth : ∀ sample packet, (f (sample, packet)).1 = packet.1) :
    (P.bind (image process f hf)).map Prod.fst = process.intensity.map Prod.fst := by
  have hProjection : (fun sample => (image process f hf sample).map Prod.fst) =ᵐ[P]
      (fun sample => (process.events sample).map Prod.fst) := by
    filter_upwards [image_ae process f hf] with sample hSample
    rw [hSample, Measure.map_map measurable_fst (show Measurable (fun packet => f (sample, packet)) from
      hf.comp measurable_prodMk_left)]
    apply congrArg (fun g => (process.events sample).map g)
    funext packet
    exact hBirth sample packet
  rw [Measure.map_bind (image process f hf).aemeasurable measurable_fst.aemeasurable,
    MeasureCampbell.Process.intensity, Measure.map_bind process.measurable_events.aemeasurable measurable_fst.aemeasurable]
  exact Measure.bind_congr_right hProjection

theorem image_finite_time (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → ℝ × E) (hf : Measurable f)
    (hBirth : ∀ sample packet, (f (sample, packet)).1 = packet.1) :
    IsFiniteMeasureOnCompacts ((P.bind (image process f hf)).map Prod.fst) := by
  rw [image_time_intensity process f hf hBirth]
  exact process.finite_time_intensity

/-- A physical packet duration transformed using its full stationary
network history has a concrete stationary Campbell/Palm process. -/
def toProcess (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → LittleLaw.PacketMark) (hf : Measurable f)
    (shift : ℝ → Ω → Ω) (hPreserving : ∀ h, MeasurePreserving (shift h) P P)
    (hSource : ∀ h sample, process.events (shift h sample) =
      (process.events sample).map (MarkedCampbell.translate h))
    (hCovariance : ∀ h sample packet, f (shift h sample, MarkedCampbell.translate h packet) =
      StationaryMarkedTransport.translate h (f (sample, packet)))
    (hBirth : ∀ sample packet, (f (sample, packet)).1 = packet.1) : MeasureCampbell.Process Ω P where
  events := image process f hf
  measurable_events := (image process f hf).measurable
  stationary := image_stationary process f hf shift hPreserving hSource hCovariance
  finite_time_intensity := image_finite_time process f hf hBirth
theorem rate_time_window (process : MeasureCampbell.Process Ω P) :
    process.rate = process.intensity.map Prod.fst (Set.Ioc (0 : ℝ) 1) := by
  rw [MeasureCampbell.Process.rate, MarkedCampbell.unitMarks_apply _ _ MeasurableSet.univ,
    Measure.map_apply measurable_fst measurableSet_Ioc]
  congr 1
  ext packet
  simp

theorem toProcess_rate (process : MeasureCampbell.Process Ω P)
    (f : Ω × LittleLaw.PacketMark → LittleLaw.PacketMark) (hf : Measurable f)
    (shift : ℝ → Ω → Ω) (hPreserving : ∀ h, MeasurePreserving (shift h) P P)
    (hSource : ∀ h sample, process.events (shift h sample) =
      (process.events sample).map (MarkedCampbell.translate h))
    (hCovariance : ∀ h sample packet, f (shift h sample, MarkedCampbell.translate h packet) =
      StationaryMarkedTransport.translate h (f (sample, packet)))
    (hBirth : ∀ sample packet, (f (sample, packet)).1 = packet.1) :
    (toProcess process f hf shift hPreserving hSource hCovariance hBirth).rate = process.rate := by
  rw [rate_time_window, rate_time_window]
  exact congrArg (fun M : Measure ℝ => M (Set.Ioc (0 : ℝ) 1)) (image_time_intensity process f hf hBirth)
end ButterflyQueues.StationaryPacketImage