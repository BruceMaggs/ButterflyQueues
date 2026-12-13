module
public import ButterflyQueues.SlottedPhysicalService
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedSourceProvenance
open Butterfly SlottedTime SlottedRoutingLaw SlottedStationaryRecords

def rootRaw {d : ℕ} : (n : ℕ) → NestedRoutingLaw.History (NativeFifoHistory.Sources d) (Address d) (n + 1) → StationaryCouplingBase.Raw d
  | 0, history => history
  | n + 1, history => rootRaw n history.1

 theorem rootRaw_source {d : ℕ} (n : ℕ)
    (history : NestedRoutingLaw.History (NativeFifoHistory.Sources d) (Address d) (n + 1)) :
    (rootRaw n history).1 = NestedRoutingLaw.source (n + 1) history := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih history.1

variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

/-- The root records in the retained stationary network are built from the
same latent Poisson times and first routing marks whose full joint law was
identified. This rules out substituting unrelated variables on the same space. -/
theorem root_records (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model hr hp hp' hLoad n hn).Sample)
    (v : Address d) (port : Bool) :
    (StationaryPacketHistory.native hr hp hp' hLoad n hn).events
        ((NativeFifoHistory.model hr hp hp' hLoad n hn).projection sample) 0 (v, port) =
      StationaryFirstLevel.state
        (SourceRoutingFactorization.packPhase
          ((rootRaw n (rawHistory hr hp hp' hLoad n hn sample)).1 v,
            (rootRaw n (rawHistory hr hp hp' hLoad n hn sample)).2 v)) port := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let old := NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)
    change (if 0 = old.reference.length then _ else
      (StationaryPacketHistory.native hr hp hp' hLoad n (by omega)).events
        (old.projection sample.val.1) 0 (v, port)) = _
    rw [ite_eq_right (by
      have hl := NativeFifoHistory.reference_length (d := d) hr hp hp' hLoad n (by omega)
      change 0 ≠ (NativeFifoHistory.model hr hp hp' hLoad n (by omega)).reference.length
      omega)]
    exact ih (by omega) sample.val.1

 theorem root_partition (raw : StationaryCouplingBase.Raw d) (v : Address d) :
    (StationaryFirstLevel.state (SourceRoutingFactorization.packPhase (raw.1 v, raw.2 v)) false).map Prod.fst +
      (StationaryFirstLevel.state (SourceRoutingFactorization.packPhase (raw.1 v, raw.2 v)) true).map Prod.fst =
        BilateralRenewal.state (raw.1 v) := by
  change RoutedPoissonWindows.splitInput false (raw.1 v, raw.2 v) +
    RoutedPoissonWindows.splitInput true (raw.1 v, raw.2 v) = _
  rw [RoutedPoissonWindows.splitInput_eq, RoutedPoissonWindows.splitInput_eq]
  unfold BilateralRenewal.state
  ext s hs
  rw [Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← tsum_add]
  apply tsum_congr
  intro i
  cases hm : raw.2 v i <;> simp [hm]

/-- Actual external arrivals of the rounded records are the original
Poisson source, split by the same local first-level routing marks. -/
theorem rounded_root_births (k : ℕ) (c : Clock)
    (sample : (Model k hr hp hp' hLoad).Sample) (v : Address (k + 1)) :
    ((SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v false).map Prod.fst +
      (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v true).map Prod.fst) =
      BilateralRenewal.state
        ((NestedRoutingLaw.source (k + 1) (rawHistory hr hp hp' hLoad k (by omega) sample)) v) := by
  unfold SlottedStationaryRecords.records
  simp only [Fin.val_zero, decide_true]
  rw [SlottedPhysicalService.input_births, SlottedPhysicalService.input_births]
  change ((StationaryPacketHistory.native hr hp hp' hLoad k (by omega)).events
    ((Model k hr hp hp' hLoad).projection sample) 0 (v, false)).map Prod.fst +
    ((StationaryPacketHistory.native hr hp hp' hLoad k (by omega)).events
    ((Model k hr hp hp' hLoad).projection sample) 0 (v, true)).map Prod.fst = _
  rw [root_records, root_records, root_partition, rootRaw_source]

 def originalSources {d : ℕ} (data : NativeFifoHistory.Sources d) : Address d → Measure ℝ :=
  fun v => BilateralRenewal.state (data v)

 include hr in
 theorem originalSources_preserving (d : ℕ) :
    MeasurePreserving (@originalSources d)
      (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate))
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  refine ⟨measurable_pi_iff.mpr (fun v => BilateralRenewal.measurable_state.comp (measurable_pi_apply v)), ?_⟩
  change (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).map
    (fun data v => BilateralRenewal.state (data v)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => BilateralRenewal.measurable_state)]
  simp_rw [PoissonOriginCalibration.samplingLaw_map_state hr]

 theorem flatten_source {Ω I : Type} [MeasurableSpace Ω] (n : ℕ) (history : NestedRoutingLaw.History Ω I n) :
    (NestedRoutingCoordinates.flatten Ω I n history).1 = NestedRoutingLaw.source n history := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih history.1

/-- Full independent Poisson external sources and all iid routing sequences,
identified using the *actual first-level arrival measures of the rounded
stationary packet records*. The marks on the right are not resampled. -/
theorem native_input_and_routing_law (k : ℕ) (c : Clock) :
    MeasurePreserving
      (fun sample : (Model k hr hp hp' hLoad).Sample =>
        ((fun v : Address (k + 1) =>
          (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v false).map Prod.fst +
          (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v true).map Prod.fst),
        (NestedRoutingCoordinates.flatten (NativeFifoHistory.Sources (k + 1)) (Address (k + 1)) (k + 1)
          (rawHistory hr hp hp' hLoad k (by omega) sample)).2))
      (Model k hr hp hp' hLoad).measure
      ((Measure.infinitePi (fun _ : Address (k + 1) => EquilibriumExponential.sourceLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  let μ := Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)
  let flat := NestedRoutingCoordinates.flatten (NativeFifoHistory.Sources (k + 1)) (Address (k + 1)) (k + 1)
  have hBase := (NestedRoutingCoordinates.flatten_preserving (ι := Address (k + 1)) μ p (k + 1)).comp
    (rawHistory_preserving hr hp hp' hLoad k (by omega))
  have hAll := ((originalSources_preserving hr (k + 1)).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (k + 1) p))).comp hBase
  have he : Prod.map (@originalSources (k + 1)) id ∘ flat ∘ rawHistory hr hp hp' hLoad k (by omega) =
      (fun sample : (Model k hr hp hp' hLoad).Sample =>
        ((fun v : Address (k + 1) =>
          (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v false).map Prod.fst +
          (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v true).map Prod.fst),
        (flat (rawHistory hr hp hp' hLoad k (by omega) sample)).2)) := by
    funext sample
    apply Prod.ext
    · funext v
      change BilateralRenewal.state ((flat (rawHistory hr hp hp' hLoad k (by omega) sample)).1 v) =
        (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v false).map Prod.fst +
        (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v true).map Prod.fst
      rw [rounded_root_births]
      exact congrArg (fun data : NativeFifoHistory.Sources (k + 1) => BilateralRenewal.state (data v))
        (flatten_source (k + 1) (rawHistory hr hp hp' hLoad k (by omega) sample))
    · rfl
  exact he ▸ hAll

end ButterflyQueues.SlottedSourceProvenance



