module
public import ButterflyQueues.PSPoissonPrefix
public import ButterflyQueues.PSArrivalCoordinates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSPoissonBusyInput

def prefixNext (m : ℕ) (gaps : ℕ → ℝ) : (Fin m → ℝ) × ℝ :=
  (fun i => gaps i.val, gaps m)

theorem measurable_prefixNext (m : ℕ) : Measurable (prefixNext m) :=
  (measurable_pi_iff.mpr (fun i : Fin m => measurable_pi_apply i.val)).prodMk (measurable_pi_apply m)

/-- The finite past prefix and its next unused gap have their full
independent exponential law under the original infinite source. -/
theorem prefixNext_preserving (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    MeasurePreserving (prefixNext m)
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate))
      ((Measure.pi (fun _ : Fin m => expMeasure rate)).prod (expMeasure rate)) := by
  letI := isProbabilityMeasure_expMeasure hr
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hPrefix : MeasurePreserving (fun x : ℕ → ℝ => fun i : Fin (m + 1) => x i.val)
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate))
      (Measure.pi (fun _ : Fin (m + 1) => expMeasure rate)) := by
    refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val), ?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => expMeasure rate)
      Fin.val_injective, Measure.infinitePi_eq_pi]
  have hSplit := measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => expMeasure rate) (Fin.last m)
  have hSwap := Measure.measurePreserving_swap
    (μ := expMeasure rate) (ν := Measure.pi (fun _ : Fin m => expMeasure rate))
  have he := hSwap.comp (hSplit.comp hPrefix)
  convert he using 1
  funext gaps
  simp [Function.comp_def, prefixNext, MeasurableEquiv.piFinSuccAbove,
    Fin.insertNthEquiv, Fin.removeNth, Fin.init]
  funext i
  rfl

def completionRegion (m : ℕ) : Set ((Fin m → ℝ) × ℝ) :=
  ExponentialRestart.survive (fun x => max 0 ((m + 1 : ℝ) - ∑ i, x i)) ∩
    ({x | PSArrivalCoordinates.GapGood x} ×ˢ Set.univ)

def busyEvent (m : ℕ) : Set (ℕ → ℝ) := prefixNext m ⁻¹' completionRegion m

theorem measurableSet_completionRegion (m : ℕ) : MeasurableSet (completionRegion m) := by
  exact (ExponentialRestart.measurableSet_survive (by fun_prop)).inter
    ((PSArrivalCoordinates.measurableSet_gapGood m).prod MeasurableSet.univ)

theorem measurableSet_busyEvent (m : ℕ) : MeasurableSet (busyEvent m) :=
  measurable_prefixNext m (measurableSet_completionRegion m)

/-- The exact finite busy-arrival law extracted from the infinite
independent exponential source, including its stopping event. -/
theorem source_busy_arrival_law (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    ((Measure.infinitePi (fun _ : ℕ => expMeasure rate)).restrict (busyEvent m)).map
      (fun gaps => PSArrivalCoordinates.cumulative m (fun i => gaps i.val)) =
      ((volume : Measure (Fin m → ℝ)).restrict {a | PSVirtualClock.PhysicalGood a}).withDensity
        (fun _ => ENNReal.ofReal (rate ^ m * Real.exp (-rate * (m + 1)))) := by
  letI := isProbabilityMeasure_expMeasure hr
  have hp := (prefixNext_preserving m rate hr).restrict_preimage (measurableSet_completionRegion m)
  have he := congrArg (fun μ : Measure ((Fin m → ℝ) × ℝ) =>
    μ.map (fun z => PSArrivalCoordinates.cumulative m z.1)) hp.map_eq
  have hEpoch : Measurable (fun z : (Fin m → ℝ) × ℝ => PSArrivalCoordinates.cumulative m z.1) := by fun_prop
  rw [Measure.map_map hEpoch
    (measurable_prefixNext m)] at he
  change _ = _ at he
  have hProd :
      ((Measure.pi (fun _ : Fin m => expMeasure rate)).restrict {x | PSArrivalCoordinates.GapGood x}).prod
        (expMeasure rate) =
      ((Measure.pi (fun _ : Fin m => expMeasure rate)).prod (expMeasure rate)).restrict
        ({x | PSArrivalCoordinates.GapGood x} ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hLaw := PSArrivalCoordinates.completed_epoch_law m rate hr
  rw [hProd, Measure.restrict_restrict
    (ExponentialRestart.measurableSet_survive (by fun_prop))] at hLaw
  exact he.trans hLaw

/-- The virtual busy-input measure, as determined by the concrete PS clock
Jacobian and the actual Poisson Janossy factor. -/
def virtualInputLaw (m : ℕ) (rate : ℝ) : Measure (Fin m → ℝ) :=
  ENNReal.ofReal (rate ^ m * Real.exp (-rate * (m + 1))) •
    ((volume : Measure (Fin m → ℝ)).restrict {x | PSVirtualClock.VirtualGood x}).withDensity
      (fun x => ENNReal.ofReal (∏ i, (PSClockCells.aliveBefore x i : ℝ)))

/-- Identification of the virtual arrival-pattern measure with the input
pattern of the original infinite Poisson source, stopped at busy completion. -/
theorem virtual_input_identification (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    MeasurePreserving PSVirtualClock.physical (virtualInputLaw m rate)
      (((Measure.infinitePi (fun _ : ℕ => expMeasure rate)).restrict (busyEvent m)).map
        (fun gaps => PSArrivalCoordinates.cumulative m (fun i => gaps i.val))) := by
  refine ⟨(PSVirtualClock.continuous_physical m).measurable, ?_⟩
  rw [source_busy_arrival_law m rate hr, withDensity_const]
  unfold virtualInputLaw
  rw [Measure.map_smul _ (PSVirtualClock.continuous_physical m).measurable.aemeasurable,
    PSClockCells.physical_map_active_density]

/-- Every stopped source input has exactly one admissible virtual pattern.
This is a pathwise statement for the actual source event, not a law premise. -/
theorem source_unique_virtual (m : ℕ) (gaps : ℕ → ℝ) (hg : gaps ∈ busyEvent m) :
    ∃! x : Fin m → ℝ, PSVirtualClock.VirtualGood x ∧
      PSVirtualClock.physical x = PSArrivalCoordinates.cumulative m (fun i => gaps i.val) := by
  have hGood : PSArrivalCoordinates.GapGood (fun i : Fin m => gaps i.val) := hg.2.1
  have hPhysical := (PSArrivalCoordinates.physicalGood_cumulative (fun i : Fin m => gaps i.val)).mpr hGood
  obtain ⟨x, hx, he⟩ := PSVirtualClock.physical_surjective _ hPhysical
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  intro y hy
  exact PSVirtualClock.physical_injective hy.1 hx (hy.2.trans he.symm)
end ButterflyQueues.PSPoissonBusyInput