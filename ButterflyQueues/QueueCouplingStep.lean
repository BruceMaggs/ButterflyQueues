module
public import ButterflyQueues.RoutedQueueRestriction
public import ButterflyQueues.FiniteQueueMeasurability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace ButterflyQueues.QueueCouplingStep
open TailCoupling RoutedQueueRestriction

noncomputable def offset (reference : TwoSidedMerge.Stream) (arrival : ℕ → ℝ) : ℤ :=
  timeCut reference.time 0 + ((alignment (positive reference) arrival).1 : ℤ) -
    ((alignment (positive reference) arrival).2 : ℤ)

noncomputable def marks (reference : TwoSidedMerge.Stream) (arrival : ℕ → ℝ)
    (routing : ℤ → Bool) : ℕ → Bool :=
  fun n => routing ((n : ℤ) + offset reference arrival)

theorem marks_align (reference : TwoSidedMerge.Stream) (arrival : ℕ → ℝ) (routing : ℤ → Bool) :
    drop (positiveMarks reference routing) (alignment (positive reference) arrival).1 =
      drop (marks reference arrival routing) (alignment (positive reference) arrival).2 := by
  funext n
  dsimp only [drop, positiveMarks, marks, offset]
  congr 1
  omega

noncomputable def selectedArrival (reference : TwoSidedMerge.Stream) (arrival : ℕ → ℝ)
    (routing : ℤ → Bool) (port : Bool) : ℕ → ℝ :=
  fun n => arrival (Nat.nth (fun k => marks reference arrival routing k = port) n)

theorem selected_equivalent (reference : TwoSidedMerge.Stream) (arrival : ℕ → ℝ)
    (routing : ℤ → Bool) (port : Bool) (q : ℝ) (hq : 0 < q)
    (hEquivalent : Equivalent arrival (positive reference))
    (hDensity : Tendsto (fun n => (Nat.count (fun k => marks reference arrival routing k = port) n : ℝ) /
      (n : ℝ)) atTop (𝓝 q)) :
    Equivalent (selectedArrival reference arrival routing port)
      (fun n => positive reference (Nat.nth (fun k => positiveMarks reference routing k = port) n)) := by
  let i := (alignment (positive reference) arrival).1
  let j := (alignment (positive reference) arrival).2
  have hA := alignment_spec (positive reference) arrival (equivalent_symm hEquivalent)
  have hM := marks_align reference arrival routing
  have hInfinite := routing_infinite_of_density _ q hq
    (density_drop (marks reference arrival routing) port q j hDensity)
  exact ⟨_, _, selected_tails arrival (positive reference) (marks reference arrival routing)
    (positiveMarks reference routing) j i hA.symm hM.symm port hInfinite⟩

theorem compare (reference : TwoSidedMerge.Stream) (arrival : ℕ → ℝ)
    (routing : ℤ → Bool) (port : Bool) (finiteInitial : InitialQueue)
    (hStable : RoutedFifo.Stable reference.time routing port)
    (hRec : BilateralSelection.Recurs routing port)
    (mean q : ℝ) (hq : 0 < q) (hLoad : q < mean)
    (hEquivalent : Equivalent arrival (positive reference))
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean))
    (hDensity : Tendsto (fun n => (Nat.count (fun k => marks reference arrival routing k = port) n : ℝ) /
      (n : ℝ)) atTop (𝓝 q)) :
    Equivalent (output finiteInitial (selectedArrival reference arrival routing port))
      (positive (departureStream reference routing port hStable hRec)) ∧
    (∀ᶠ t : ℝ in atTop,
      queueWorkload (selectedArrival reference arrival routing port) finiteInitial.clearance t =
        bilateralWorkload (selected reference routing port hRec).time
          (RoutedFifo.selectedDeparture reference.time routing port) t) := by
  let finiteA := selectedArrival reference arrival routing port
  let referenceA := fun n => positive reference
    (Nat.nth (fun k => positiveMarks reference routing k = port) n)
  let referenceInitial := initial reference routing port hStable hRec
  have hSelected : Equivalent finiteA referenceA := selected_equivalent reference arrival routing port q hq
    hEquivalent hDensity
  have hSelectedMean : Tendsto (fun n => finiteA n / (n : ℝ)) atTop (𝓝 (mean * q⁻¹)) :=
    selectedArrival_average arrival _ mean q hq hMean hDensity
  have hQueueLoad : 1 < mean * q⁻¹ := by
    simpa only [div_eq_mul_inv] using (lt_div_iff₀ hq).mpr (show 1 * q < mean by simpa using hLoad)
  constructor
  · have hOutput : (output referenceInitial referenceA) =
        positive (departureStream reference routing port hStable hRec) :=
      funext (output_restriction reference routing port hStable hRec)
    rw [← hOutput]
    apply equivalent_trans (prepend_equivalent _ _)
    apply equivalent_trans (fifo_equivalent finiteA referenceA finiteInitial.clearance
      referenceInitial.clearance (mean * q⁻¹) hSelected hQueueLoad hSelectedMean)
    exact equivalent_symm (prepend_equivalent _ _)
  · have hCouple := queueWorkload_eventually_eq finiteA referenceA finiteInitial.clearance
      referenceInitial.clearance (mean * q⁻¹) hSelected hQueueLoad hSelectedMean
    filter_upwards [hCouple, eventually_ge_atTop (0 : ℝ)] with t ht hNonneg
    exact ht.trans (workload_restriction reference routing port hStable hRec t hNonneg)

end ButterflyQueues.QueueCouplingStep
