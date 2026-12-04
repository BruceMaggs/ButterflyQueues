module
public import ButterflyQueues.CanonicalStationaryFamily
public import ButterflyQueues.BoundaryInputs

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal Topology

namespace ButterflyQueues.BoundaryFifoFamily
open Butterfly CanonicalStationaryFamily

abbrev ActiveFamily (dimension : ℕ) (rate : ℝ≥0) :=
  Family (Address dimension) (fun _ => (rate : ℝ)⁻¹)

variable {dimension : ℕ} {rate : ℝ≥0}

theorem reciprocal_gt_one (hr : 0 < rate) (hRate : (rate : ℝ) < 1) : 1 < (rate : ℝ)⁻¹ := by
  exact (one_lt_inv₀ (show 0 < (rate : ℝ) from hr)).mpr hRate

theorem bounded_departure_recursion (arrival : ℤ → ℝ)
    (hBound : ∀ i, BddAbove (Set.range (Loynes.pastSum (TwoSidedFifo.increment arrival) i))) (i :
      ℤ) :
    TwoSidedFifo.departure arrival (i + 1) =
      max (arrival (i + 1)) (TwoSidedFifo.departure arrival i) + 1 := by
  unfold TwoSidedFifo.departure TwoSidedFifo.waiting
  rw [Loynes.backwardWorkload_recursion _ _ (hBound i) (hBound (i + 1)), add_max, add_zero]
  congr 1
  congr 1
  unfold TwoSidedFifo.increment
  ring

theorem bounded_departure_separated (arrival : ℤ → ℝ)
    (hBound : ∀ i, BddAbove (Set.range (Loynes.pastSum (TwoSidedFifo.increment arrival) i))) :
    TwoSidedMerge.Separated (TwoSidedFifo.departure arrival) := by
  intro i
  rw [bounded_departure_recursion arrival hBound i]
  have h := le_max_right (arrival (i + 1)) (TwoSidedFifo.departure arrival i)
  linarith

def Good (family : ActiveFamily dimension rate) (ω : family.Sample) : Prop :=
  ∀ address : Address dimension, ∀ i : ℤ,
    BddAbove (Set.range (Loynes.pastSum (TwoSidedFifo.increment (family.stream ω address).time) i))

theorem measurableSet_good (family : ActiveFamily dimension rate) :
    MeasurableSet {ω | Good family ω} := by
  have hZ (address : Address dimension) (i : ℤ) :
      Measurable (fun ω => TwoSidedFifo.increment (family.stream ω address).time i) :=
    measurable_const.sub ((family.measurable_time address (i + 1)).sub (family.measurable_time
      address i))
  have hSet : {ω | Good family ω} = ⋂ address : Address dimension,
      {ω | ∀ i : ℤ, BddAbove
        (Set.range (Loynes.pastSum (TwoSidedFifo.increment (family.stream ω address).time) i))} :=
          by
    ext ω
    simp [Good]
  rw [hSet]
  exact MeasurableSet.iInter (fun address => RoutedFifo.measurableSet_bounded_past _ (hZ address))

theorem ae_good (family : ActiveFamily dimension rate) (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ ω ∂family.measure, Good family ω := by
  filter_upwards [family.rates] with ω hω
  intro address i
  exact Loynes.pastSum_bounded _ i
    (TwoSidedFifo.backwardStable_of_average _ (rate : ℝ)⁻¹ (reciprocal_gt_one hr hRate) (hω
      address) i)

theorem ae_backward_drift (family : ActiveFamily dimension rate) (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    ∀ᵐ ω ∂family.measure, ∀ address : Address dimension,
      TwoSidedFifo.BackwardStable (family.stream ω address).time := by
  filter_upwards [family.rates] with ω hω
  intro address
  exact TwoSidedFifo.backwardStable_of_average _ (rate : ℝ)⁻¹
    (reciprocal_gt_one hr hRate) (hω address)

theorem good_shift (family : ActiveFamily dimension rate) (ω : family.Sample)
    (hGood : Good family ω) (h : ℝ) : Good family (family.shift h ω) := by
  intro address i
  have hA : (family.stream (family.shift h ω) address).time =
      fun j => (family.stream ω address).time (j + family.offset h ω address) + h :=
    funext (family.covariance h ω address)
  have hPast : Loynes.pastSum (TwoSidedFifo.increment (family.stream (family.shift h ω)
    address).time) i =
      Loynes.pastSum (TwoSidedFifo.increment (family.stream ω address).time) (i + family.offset h ω
        address) := by
    rw [hA, TwoSidedFifo.increment_translate, TwoSidedFifo.increment_relabel]
    funext n
    unfold Loynes.pastSum
    apply Finset.sum_congr rfl
    intro j _
    change TwoSidedFifo.increment (family.stream ω address).time (i - 1 - (j : ℤ) + family.offset h
      ω address) = _
    congr 1
    omega
  rw [hPast]
  exact hGood address _

abbrev GoodSample (family : ActiveFamily dimension rate) := {ω : family.Sample // Good family ω}

noncomputable def goodLaw (family : ActiveFamily dimension rate) : Measure (GoodSample family) :=
  FullMeasureSubtype.law family.measure {ω | Good family ω}

/-- The only incoming nonempty arc is supplied by the inverse of the active
port's address permutation. The other port is absent, not a second stream. -/
noncomputable def next (family : ActiveFamily dimension rate) (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (active : Bool) (stage : Fin dimension) : ActiveFamily dimension rate
      := by
  let pred := fun address => nextAddress stage address active
  have hFull := ae_good family hr hRate
  refine
    { Sample := GoodSample family
      measurableSpace := inferInstance
      measure := goodLaw family
      probability := FullMeasureSubtype.law_probability (measurableSet_good family) hFull
      stream := fun ω address => TwoSidedMerge.ofSeparated
        (TwoSidedFifo.departure (family.stream ω.val (pred address)).time)
          (bounded_departure_separated _ (ω.property (pred address)))
      measurable_time := fun address i =>
        (TwoSidedFifo.measurable_departure _ (family.measurable_time (pred address)) i).comp
          measurable_subtypeVal
      shift := fun h => FullMeasureSubtype.lift (s := {ω | Good family ω}) (family.shift h)
        (fun ω hGood => good_shift family ω hGood h)
      preserving := fun h => FullMeasureSubtype.lift_preserving (measurableSet_good family) hFull
        (family.shift h) (family.preserving h) (fun ω hGood => good_shift family ω hGood h)
      offset := fun h ω address => family.offset h ω.val (pred address)
      measurable_offset := fun h address =>
        (family.measurable_offset h (pred address)).comp measurable_subtypeVal
      covariance := ?_
      rates := ?_ }
  · intro h ω address i
    have hA : (family.stream (family.shift h ω.val) (pred address)).time =
        fun j => (family.stream ω.val (pred address)).time
          (j + family.offset h ω.val (pred address)) + h :=
      funext (family.covariance h ω.val (pred address))
    change TwoSidedFifo.departure (family.stream (family.shift h ω.val) (pred address)).time i = _
    rw [hA, TwoSidedFifo.departure_translate, TwoSidedFifo.departure_relabel]
    rfl
  · have hRates := (FullMeasureSubtype.inclusion_preserving (measurableSet_good family)
      hFull).quasiMeasurePreserving.ae family.rates
    filter_upwards [hRates] with ω hω
    intro address i
    exact TwoSidedFifo.departure_past_average (family.stream ω.val (pred address)).time
      (TwoSidedFifo.backwardStable_of_average _ (rate : ℝ)⁻¹
        (reciprocal_gt_one hr hRate) (hω (pred address))) i (rate : ℝ)⁻¹
          (reciprocal_gt_one hr hRate) (hω (pred address) i)

theorem next_time (family : ActiveFamily dimension rate) (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (active : Bool) (stage : Fin dimension)
    (ω : (next family hr hRate active stage).Sample) (address : Address dimension) (i : ℤ) :
    ((next family hr hRate active stage).stream ω address).time i =
      TwoSidedFifo.departure (family.stream ω.val (nextAddress stage address active)).time i := rfl

theorem next_fifo_recursion (family : ActiveFamily dimension rate) (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (active : Bool) (stage : Fin dimension)
    (ω : (next family hr hRate active stage).Sample) (address : Address dimension) (i : ℤ) :
    ((next family hr hRate active stage).stream ω address).time (i + 1) =
      max ((family.stream ω.val (nextAddress stage address active)).time (i + 1))
        (((next family hr hRate active stage).stream ω address).time i) + 1 :=
  bounded_departure_recursion _ (ω.property (nextAddress stage address active)) i

noncomputable def iterate (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (active : Bool) :
    List (Fin dimension) → ActiveFamily dimension rate → ActiveFamily dimension rate
  | [], family => family
  | stage :: stages, family => iterate hr hRate active stages (next family hr hRate active stage)

noncomputable def initialSource (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) :
    Source (BilateralButterflyConstruction.sourceLaw dimension rate
      (BoundaryInputs.routingParameter active))
      (StationaryFirstMerge.law dimension rate (BoundaryInputs.routingParameter active))
      (fun _ : Address dimension => (rate : ℝ)⁻¹) where
  sourceMap := BilateralButterflyConstruction.configuration
  measurable_sourceMap := BilateralButterflyConstruction.measurable_configuration dimension
  sourceMap_law := BilateralButterflyConstruction.sourceLaw_map_configuration dimension hr _
  points configuration address := StationaryFirstMerge.departures configuration address active
  measurable_points address := StationaryFirstMerge.measurable_departures dimension address active
  shift h := StationaryFirstMerge.moveOrigin (-h)
  preserving h := StationaryFirstMerge.moveOrigin_preserving dimension hr _ (-h)
  covariance h configuration address := by
    rw [StationaryFirstMerge.departures_covariance]
    congr 1
    funext t
    ring
  represents := by
    have := FirstLevelDepartureStreams.samplingLaw_probability hr (BoundaryInputs.routingParameter
      active)
    rw [ae_all_iff]
    intro address
    have hLocal := FirstLevelDepartureStreams.stationary_departures_positive_port hr
      (BoundaryInputs.routingParameter active) ((BoundaryInputs.load_iff rate active).mpr hRate)
      active (by rw [BoundaryInputs.active_probability]; norm_num)
    simp only [BoundaryInputs.active_probability, inv_one, mul_one] at hLocal
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address dimension => FirstLevelDepartureStreams.samplingLaw rate
        (BoundaryInputs.routingParameter active)) address).quasiMeasurePreserving.ae hLocal

noncomputable def initial (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) : ActiveFamily dimension rate := by
  have := StationaryFirstMerge.law_probability dimension hr (BoundaryInputs.routingParameter active)
  exact (initialSource dimension hr hRate active).family

theorem initial_points_law (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) :
    (initial dimension hr hRate active).measure.map (fun ω => fun address =>
      TwoSidedMerge.countingMeasure ((initial dimension hr hRate active).stream ω address)) =
      (StationaryFirstMerge.law dimension rate (BoundaryInputs.routingParameter active)).map
        (fun configuration address => StationaryFirstMerge.departures configuration address active)
          := by
  have := StationaryFirstMerge.law_probability dimension hr (BoundaryInputs.routingParameter active)
  exact (initialSource dimension hr hRate active).family_points_law

noncomputable def serviceFamily (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (level : Fin dimension) : ActiveFamily dimension rate :=
  iterate hr hRate active ((List.finRange dimension).take level.val)
    (initial dimension hr hRate active)

end ButterflyQueues.BoundaryFifoFamily
