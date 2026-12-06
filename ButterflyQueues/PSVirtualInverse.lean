module
public import ButterflyQueues.PSVirtualFrameCoordinates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualInverse
abbrev Good (m : ℕ) := {x : Fin m → ℝ // PSVirtualClock.VirtualGood x}

instance good_nonempty (m : ℕ) : Nonempty (Good m) := by
  refine ⟨⟨fun i => ((i.val : ℝ) + 1) / 2, ?_⟩⟩
  have he := (PSVirtualFrameCoordinates.virtualGood_chain m (fun k => (k : ℝ) / 2) (by simp)).mpr
    (show ∀ i : Fin m, (i.val : ℝ) / 2 < ((i.val + 1 : ℕ) : ℝ) / 2 ∧
      ((i.val + 1 : ℕ) : ℝ) / 2 - (i.val : ℝ) / 2 < 1 by intro i; push_cast; constructor <;> linarith)
  simpa only [Nat.cast_add, Nat.cast_one] using he

theorem embedding (m : ℕ) : MeasurableEmbedding (fun x : Good m => PSVirtualClock.physical x.val) := by
  letI := (PSClockCells.isOpen_virtualGood m).measurableSet.standardBorel
  apply ((PSVirtualClock.continuous_physical m).measurable.comp measurable_subtypeVal).measurableEmbedding
  intro x y h
  exact Subtype.ext (PSVirtualClock.physical_injective x.property y.property h)

def inverse (m : ℕ) (a : Fin m → ℝ) : Fin m → ℝ := ((embedding m).invFun a).val

theorem measurable_inverse (m : ℕ) : Measurable (inverse m) :=
  measurable_subtypeVal.comp (embedding m).measurable_invFun

theorem inverse_good (m : ℕ) (a : Fin m → ℝ) : PSVirtualClock.VirtualGood (inverse m a) :=
  ((embedding m).invFun a).property

theorem inverse_physical {m : ℕ} (x : Fin m → ℝ) (hx : PSVirtualClock.VirtualGood x) :
    inverse m (PSVirtualClock.physical x) = x :=
  congrArg Subtype.val ((embedding m).leftInverse_invFun (⟨x, hx⟩ : Good m))

theorem physical_inverse {m : ℕ} (a : Fin m → ℝ) (ha : PSVirtualClock.PhysicalGood a) :
    PSVirtualClock.physical (inverse m a) = a := by
  obtain ⟨x, hx, rfl⟩ := PSVirtualClock.physical_surjective a ha
  rw [inverse_physical x hx]

theorem virtual_support (m : ℕ) (rate : ℝ) :
    ∀ᵐ x ∂PSPoissonBusyInput.virtualInputLaw m rate, PSVirtualClock.VirtualGood x := by
  unfold PSPoissonBusyInput.virtualInputLaw
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (PSClockCells.isOpen_virtualGood m).measurableSet)

/-- Measurably recovering the virtual pattern from the actual stopped
Poisson input gives the identified virtual law, not merely a right inverse
between unmeasured sets. -/
theorem source_inverse_law (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    ((((Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate)).restrict
      (PSPoissonBusyInput.busyEvent m)).map
        (fun g => PSArrivalCoordinates.cumulative m (fun i => g i.val))).map (inverse m)) =
      PSPoissonBusyInput.virtualInputLaw m rate := by
  have he := congrArg (fun μ : Measure (Fin m → ℝ) => μ.map (inverse m))
    (PSPoissonBusyInput.virtual_input_identification m rate hr).map_eq
  rw [Measure.map_map (measurable_inverse m) (PSVirtualClock.continuous_physical m).measurable] at he
  have hc : (inverse m ∘ PSVirtualClock.physical) =ᵐ[PSPoissonBusyInput.virtualInputLaw m rate] id := by
    filter_upwards [virtual_support m rate] with x hx
    exact inverse_physical x hx
  rw [Measure.map_congr hc, Measure.map_id] at he
  exact he.symm
end ButterflyQueues.PSVirtualInverse