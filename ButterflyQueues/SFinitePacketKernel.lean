module
public import ButterflyQueues.MeasureCampbell
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.SFinitePacketKernel
attribute [local instance] Classical.propDecidable
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def binSet (κ : Kernel α β) (m : ℕ) : Set α :=
  {a | κ a Set.univ ≤ (m : ENNReal) ∧ ∀ j : Fin m, ¬ κ a Set.univ ≤ (j.val : ENNReal)}

theorem measurableSet_binSet (κ : Kernel α β) (m : ℕ) : MeasurableSet (binSet κ m) := by
  have hm := Kernel.measurable_coe κ MeasurableSet.univ
  have hUpper : MeasurableSet {a | κ a Set.univ ≤ (m : ENNReal)} := measurableSet_le hm measurable_const
  have hLower : MeasurableSet (⋂ j : Fin m, {a | ¬ κ a Set.univ ≤ (j.val : ENNReal)}) := by
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_le hm measurable_const).compl
  simpa only [binSet, Set.ofPred_and, Set.ofPred_forall] using hUpper.inter hLower
def boundedPiece (κ : Kernel α β) (m : ℕ) : Kernel α β :=
  Kernel.piecewise (measurableSet_binSet κ m) κ 0

instance boundedPiece_finite (κ : Kernel α β) (m : ℕ) : IsFiniteKernel (boundedPiece κ m) where
  exists_univ_le := by
    refine ⟨(m : ENNReal), by simp, ?_⟩
    intro a
    change (if a ∈ binSet κ m then κ a else 0) Set.univ ≤ (m : ENNReal)
    split_ifs with h
    · exact h.1
    · simp

def finiteVersion (κ : Kernel α β) : Kernel α β := Kernel.sum (boundedPiece κ)

instance finiteVersion_sfinite (κ : Kernel α β) : IsSFiniteKernel (finiteVersion κ) := by
  unfold finiteVersion
  infer_instance

theorem finiteVersion_eq (κ : Kernel α β) (a : α) (hFinite : κ a Set.univ ≠ ⊤) :
    finiteVersion κ a = κ a := by
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hFinite
  have hExists : ∃ m : ℕ, κ a Set.univ ≤ (m : ENNReal) := ⟨m, hm.le⟩
  let chosen := Nat.find hExists
  have hChosen : a ∈ binSet κ chosen := ⟨Nat.find_spec hExists, fun j => Nat.find_min hExists j.isLt⟩
  have hOther : ∀ j, j ≠ chosen → a ∉ binSet κ j := by
    intro j hj hBin
    have hcj : chosen ≤ j := Nat.find_min' hExists hBin.1
    have hjc : j ≤ chosen := by
      by_contra h
      exact (hBin.2 ⟨chosen, by omega⟩) (Nat.find_spec hExists)
    exact hj (by omega)
  ext s hs
  rw [finiteVersion, Kernel.sum_apply, Measure.sum_apply _ hs]
  rw [tsum_eq_single chosen]
  · change (if a ∈ binSet κ chosen then κ a else 0) s = κ a s
    rw [ite_eq_left hChosen]
  · intro j hj
    change (if a ∈ binSet κ j then κ a else 0) s = 0
    rw [ite_eq_right (hOther j hj)]
    simp

/-- A random measure with a sigma-finite mean admits a measurable
s-finite kernel version agreeing almost surely. This permits measurable
history-dependent marking of the actual packet records. -/
theorem exists_sfinite_version (P : Measure α) (κ : Kernel α β) [SigmaFinite (P.bind κ)] :
    ∃ ν : Kernel α β, IsSFiniteKernel ν ∧ ν =ᵐ[P] κ := by
  let M := P.bind κ
  let regions : ℕ → Set β := disjointed (spanningSets M)
  have hRegions (n : ℕ) : MeasurableSet (regions n) :=
    MeasurableSet.disjointed (fun n => measurableSet_spanningSets M n) n
  let restricted : ℕ → Kernel α β := fun n => Kernel.restrict κ (hRegions n)
  let ν := Kernel.sum (fun n => finiteVersion (restricted n))
  refine ⟨ν, by dsimp [ν]; infer_instance, ?_⟩
  have hFinite (n : ℕ) : ∀ᵐ a ∂P, (restricted n) a Set.univ ≠ ⊤ := by
    have hBound : M (regions n) < ⊤ :=
      (measure_mono (disjointed_subset (spanningSets M) n)).trans_lt (measure_spanningSets_lt_top M n)
    have hAE : ∀ᵐ a ∂P, κ a (regions n) < ⊤ := by
      apply ae_lt_top (Kernel.measurable_coe κ (hRegions n))
      exact (Measure.bind_apply (hRegions n) κ.aemeasurable).symm ▸ hBound.ne
    filter_upwards [hAE] with a ha
    simpa [restricted, Kernel.restrict_apply] using ha.ne
  filter_upwards [ae_all_iff.mpr hFinite] with a ha
  change Kernel.sum (fun n => finiteVersion (restricted n)) a = κ a
  rw [Kernel.sum_apply]
  have hEach (n : ℕ) : finiteVersion (restricted n) a = (κ a).restrict (regions n) := by
    rw [finiteVersion_eq _ _ (ha n)]
    rfl
  simp_rw [hEach]
  exact sum_restrict_disjointed_spanningSets (κ a) M
theorem process_intensity_sigmaFinite (P : Measure α) (process : MeasureCampbell.Process α P) :
    SigmaFinite process.intensity := by
  let : IsFiniteMeasureOnCompacts (process.intensity.map Prod.fst) := process.finite_time_intensity
  let : IsFiniteMeasure (MarkedCampbell.unitMarks process.intensity) := MarkedCampbell.unitMarks_finite process.intensity
  rw [MarkedCampbell.eq_volume_prod_unitMarks process.intensity process.intensity_stationary]
  infer_instance

theorem exists_process_version (P : Measure α) (process : MeasureCampbell.Process α P) :
    ∃ ν : Kernel α LittleLaw.PacketMark, IsSFiniteKernel ν ∧ ν =ᵐ[P] process.events := by
  let : SigmaFinite process.intensity := process_intensity_sigmaFinite P process
  let κ : Kernel α LittleLaw.PacketMark := ⟨process.events, process.measurable_events⟩
  let : SigmaFinite (P.bind κ) := by
    change SigmaFinite process.intensity
    infer_instance
  exact exists_sfinite_version P κ

def version (P : Measure α) (process : MeasureCampbell.Process α P) : Kernel α LittleLaw.PacketMark :=
  (exists_process_version P process).choose

instance version_sfinite (P : Measure α) (process : MeasureCampbell.Process α P) :
    IsSFiniteKernel (version P process) := (exists_process_version P process).choose_spec.1

theorem version_ae (P : Measure α) (process : MeasureCampbell.Process α P) :
    version P process =ᵐ[P] process.events := (exists_process_version P process).choose_spec.2

/-- Jointly measurable history-dependent marking of actual packet
measures, using a certified s-finite kernel version. -/
def mapped {γ : Type*} [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : Measurable f) : Kernel α γ where
  toFun a := (κ a).map (fun b => f (a, b))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hJoint : Measurable ((f ⁻¹' s).indicator (fun _ => (1 : ENNReal))) :=
      measurable_const.indicator (hs.preimage hf)
    have hIntegral := hJoint.lintegral_kernel_prod_right' (κ := κ)
    have hEq : (fun a => (κ a).map (fun b => f (a, b)) s) =
        (fun a => ∫⁻ b, (f ⁻¹' s).indicator (fun _ => (1 : ENNReal)) (a, b) ∂κ a) := by
      funext a
      have hfa : Measurable (fun b => f (a, b)) := hf.comp measurable_prodMk_left
      rw [Measure.map_apply hfa hs, ← lintegral_indicator_one (hs.preimage hfa)]
      apply lintegral_congr
      intro b
      rw [Set.indicator_apply, Set.indicator_apply]
      rfl
    rw [hEq]
    exact hIntegral

theorem mapped_version_ae {γ : Type*} [MeasurableSpace γ]
    (P : Measure α) (process : MeasureCampbell.Process α P) (f : α × LittleLaw.PacketMark → γ)
    (hf : Measurable f) :
    mapped (version P process) f hf =ᵐ[P] (fun a => (process.events a).map (fun packet => f (a, packet))) := by
  filter_upwards [version_ae P process] with a ha
  change ((version P process) a).map _ = _
  rw [ha]
end ButterflyQueues.SFinitePacketKernel