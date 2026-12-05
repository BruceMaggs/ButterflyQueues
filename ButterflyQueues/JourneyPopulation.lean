module
public import ButterflyQueues.NativeLocalMarginals
public import ButterflyQueues.NativeCumulativeDelay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.JourneyPopulation
open Butterfly StationaryPacketHistory NativePacketJourney PacketJourneyTransport
open NativeJourneyMarginals NativeLocalMarginals LocalPacketFlow
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

theorem presence_split (a b c t : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    LittleLaw.presentAt t (a, (c - a).toNNReal) =
      LittleLaw.presentAt t (a, (b - a).toNNReal) +
        LittleLaw.presentAt t (b, (c - b).toNNReal) := by
  simp only [LittleLaw.presentAt, Real.coe_toNNReal _ (sub_nonneg.mpr (hab.trans hbc)),
    Real.coe_toNNReal _ (sub_nonneg.mpr hab), Real.coe_toNNReal _ (sub_nonneg.mpr hbc),
    add_sub_cancel, Set.indicator_apply, Set.mem_Ico, Prod.fst, Prod.snd]
  split_ifs <;> simp_all <;> linarith

def elapsedMark (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample)
    (root : Address d × Bool) (packet : LittleLaw.PacketMark) : LittleLaw.PacketMark :=
  (packet.1, ((journey hr hp hp' hLoad n hn sample root packet).2 - packet.1).toNNReal)

theorem measurable_elapsedMark (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample)
    (root : Address d × Bool) : Measurable (elapsedMark hr hp hp' hLoad n hn sample root) := by
  exact measurable_fst.prodMk (((measurable_snd.comp
    ((measurable_journey hr hp hp' hLoad n hn root).comp measurable_prodMk_left)).sub measurable_fst).real_toNNReal)

def rootPopulation (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample) (t : ℝ) : ENNReal :=
  ∑ root : Address d × Bool, ∫⁻ packet,
    LittleLaw.presentAt t (elapsedMark hr hp hp' hLoad n hn sample root packet)
      ∂(native hr hp hp' hLoad n hn).events sample 0 root

def lastPopulation (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample) (t : ℝ) : ENNReal :=
  ∑ q : Address d × Bool, population ((native hr hp hp' hLoad n hn).events sample n q) t

theorem local_population (n : ℕ) (hn : n + 1 < d) (t : ℝ) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.measure,
    let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin d := ⟨n, by omega⟩
    (∑ root : Address d × Bool, ∫⁻ packet,
      LittleLaw.presentAt t (localRecord old.base.input stage sample
        (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)).2
      ∂(native hr hp hp' hLoad (n + 1) hn).events sample 0 root) =
      lastPopulation hr hp hp' hLoad (n + 1) hn sample t := by
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  have hObs : Measurable (fun tagged : TaggedPacket d => LittleLaw.presentAt t tagged.2) :=
    (measurable_presence t).comp measurable_snd
  filter_upwards [journey_local_measure hr hp hp' hLoad n hn] with sample hSample
  have hIntegral := congrArg (fun M : Measure (TaggedPacket d) =>
    ∫⁻ tagged, LittleLaw.presentAt t tagged.2 ∂M) hSample
  rw [rootLocalRecords, lintegral_sum_measure] at hIntegral
  simp only [lintegral_sum_measure, tsum_fintype] at hIntegral
  have hLocal : Measurable (localRecord old.base.input stage sample) :=
    (measurable_localRecord old.base.input stage).comp measurable_prodMk_left
  have hEach (root : Address d × Bool) : Measurable (fun packet => localRecord old.base.input stage sample
      (journey hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)) :=
    hLocal.comp ((measurable_journey hr hp hp' hLoad n (by omega) root).comp measurable_prodMk_left)
  have hLeft (root : Address d × Bool) :
      (∫⁻ tagged, LittleLaw.presentAt t tagged.2 ∂
        (((native hr hp hp' hLoad (n + 1) hn).events sample 0 root).map
          (fun packet => localRecord old.base.input stage sample
            (journey hr hp hp' hLoad n (by omega)
              (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)))) =
      ∫⁻ packet, LittleLaw.presentAt t (localRecord old.base.input stage sample
        (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)).2
        ∂(native hr hp hp' hLoad (n + 1) hn).events sample 0 root :=
    lintegral_map hObs (hEach root)
  have hRight (q : Address d × Bool) :
      (∫⁻ tagged, LittleLaw.presentAt t tagged.2 ∂
        (((native hr hp hp' hLoad (n + 1) hn).events sample (n + 1) q).map
          (fun packet => (q, packet)))) =
      population ((native hr hp hp' hLoad (n + 1) hn).events sample (n + 1) q) t :=
    lintegral_map hObs (measurable_const.prodMk measurable_id)
  change (∑ root : Address d × Bool, _) = (∑ q : Address d × Bool, _) at hIntegral
  simp only [hRight] at hIntegral
  refine Eq.trans ?_ hIntegral
  apply Finset.sum_congr rfl
  intro root _
  exact (hLeft root).symm

theorem rootPopulation_succ (k n : ℕ) (hn : n + 1 < k + 1) (t : ℝ) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad (n + 1) hn).reference.base.measure,
    let old := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin (k + 1) := ⟨n, by omega⟩
    rootPopulation hr hp hp' hLoad (n + 1) hn sample t =
      rootPopulation hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) t +
      lastPopulation hr hp hp' hLoad (n + 1) hn sample t := by
  let old := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin (k + 1) := ⟨n, by omega⟩
  have hBirth := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae
    (ae_all_iff.mpr (fun root => NativeCumulativeDelay.journey_ge_birth k hr hp hp' hLoad n (by omega) root))
  have hRelease := ae_all_iff.mpr (fun root =>
    journey_one_step_release (hr := hr) (hp := hp) (hp' := hp') (hLoad := hLoad) n hn root)
  filter_upwards [hBirth, hRelease, local_population hr hp hp' hLoad n hn t]
    with sample hBefore hAfter hLocal
  dsimp only at hLocal ⊢
  rw [← hLocal, rootPopulation, rootPopulation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro root _
  have hRoot := root_events_next hr hp hp' hLoad n hn sample root
  have hB := hBefore root
  change (∀ᵐ packet ∂(native hr hp hp' hLoad n (by omega)).events
    (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) 0 root,
      packet.1 ≤ (journey hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet).2) at hB
  rw [← hRoot] at hB
  have hR := hAfter root
  change (∀ᵐ packet ∂(native hr hp hp' hLoad (n + 1) hn).events sample 0 root,
    (journey hr hp hp' hLoad n (by omega)
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet).2 + 1 ≤
      (journey hr hp hp' hLoad (n + 1) hn sample root packet).2) at hR
  rw [← hRoot]
  have hMeas : Measurable (fun packet => LittleLaw.presentAt t
      (elapsedMark hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)) :=
    (measurable_presence t).comp (measurable_elapsedMark hr hp hp' hLoad n (by omega) _ root)
  rw [← lintegral_add_left hMeas]
  apply lintegral_congr_ae
  filter_upwards [hB, hR] with packet hB hR
  exact presence_split packet.1
    (journey hr hp hp' hLoad n (by omega)
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet).2
    (journey hr hp hp' hLoad (n + 1) hn sample root packet).2 t hB (by linarith)

def prefixPopulation (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample) (t : ℝ) : ENNReal :=
  ∑ level ∈ Finset.range (n + 1), ∑ q : Address d × Bool,
    population ((native hr hp hp' hLoad n hn).events sample level q) t

theorem prefixPopulation_succ (n : ℕ) (hn : n + 1 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) (t : ℝ) :
    let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin d := ⟨n, by omega⟩
    prefixPopulation hr hp hp' hLoad (n + 1) hn sample t =
      prefixPopulation hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) t +
      lastPopulation hr hp hp' hLoad (n + 1) hn sample t := by
  dsimp only
  rw [prefixPopulation, Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro level hLevel
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun M => population M t)
  change (if level = (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
  rw [ite_eq_right (by rw [NativeFifoHistory.reference_length]; have := Finset.mem_range.mp hLevel; omega)]

theorem rootPopulation_zero (hn : 0 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad 0 hn).reference.base.Sample) (t : ℝ) :
    rootPopulation hr hp hp' hLoad 0 hn sample t = prefixPopulation hr hp hp' hLoad 0 hn sample t := by
  simp only [rootPopulation, prefixPopulation, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  apply Finset.sum_congr rfl
  intro root _
  apply lintegral_congr
  intro packet
  congr 1
  apply Prod.ext
  · rfl
  · change (packet.1 + (packet.2 : ℝ) - packet.1).toNNReal = packet.2
    simp

theorem rootPopulation_eq_prefix (k n : ℕ) (hn : n < k + 1) (t : ℝ) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure,
      rootPopulation hr hp hp' hLoad n hn sample t = prefixPopulation hr hp hp' hLoad n hn sample t := by
  induction n with
  | zero => exact Eventually.of_forall (fun sample => rootPopulation_zero hr hp hp' hLoad hn sample t)
  | succ n ih =>
      let old := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin (k + 1) := ⟨n, by omega⟩
      have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae (ih (by omega))
      filter_upwards [hOld, rootPopulation_succ hr hp hp' hLoad k n hn t] with sample hOld hStep
      dsimp only at hStep
      rw [hStep, hOld, prefixPopulation_succ]
end ButterflyQueues.JourneyPopulation