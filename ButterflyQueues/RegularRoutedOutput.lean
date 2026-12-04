module
public import ButterflyQueues.RoutedDepartureCovariance
public import ButterflyQueues.SeparatedStream
public import ButterflyQueues.FullMeasureSubtype

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology

namespace ButterflyQueues.RoutedFifo

theorem separated_selectedDeparture (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hBound : ∀ i, BddAbove (Set.range (Loynes.pastSum (increment arrival marks port) i)))
    (hRec : BilateralSelection.Recurs marks port) :
    TwoSidedMerge.Separated (selectedDeparture arrival marks port) := by
  let start := fun i => arrival i + waiting arrival marks port i
  have hStep (i : ℤ) : start (i + 1) = max (arrival (i + 1)) (start i + work marks port i) := by
    unfold start waiting
    rw [Loynes.backwardWorkload_recursion _ _ (hBound i) (hBound (i + 1)), add_max, add_zero]
    congr 1
    unfold increment
    ring
  have hMono : Monotone start := by
    apply monotone_int_of_le_succ
    intro i
    rw [hStep]
    have hWork : 0 ≤ work marks port i := by
      unfold work QueueInput.routedWork
      split_ifs <;> norm_num
    exact (le_add_of_nonneg_right hWork).trans (le_max_right _ _)
  intro i
  let a := BilateralSelection.index marks port i
  let b := BilateralSelection.index marks port (i + 1)
  have hAB : a < b := (BilateralSelection.index_strictMono marks port hRec) (by omega)
  have hWork : work marks port a = 1 := by
    simp only [work, QueueInput.routedWork, BilateralSelection.index_mem marks port hRec,
      ↓reduceIte, a]
  have hOne : start a + 1 ≤ start (a + 1) := by
    rw [hStep, hWork]
    exact le_max_right _ _
  have hLater := hMono (show a + 1 ≤ b by omega)
  change start a + 1 + 1 ≤ start b + 1
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_bounded_past (z : Ω → ℤ → ℝ)
    (hZ : ∀ i, Measurable (fun ω => z ω i)) :
    MeasurableSet {ω | ∀ i : ℤ, BddAbove (Set.range (Loynes.pastSum (z ω) i))} := by
  have hPast (i : ℤ) (n : ℕ) : Measurable (fun ω => Loynes.pastSum (z ω) i n) :=
    Finset.measurable_sum _ (fun j _ => hZ (i - 1 - j))
  have hSet : {ω | ∀ i : ℤ, BddAbove (Set.range (Loynes.pastSum (z ω) i))} =
      ⋂ i : ℤ, ⋃ b : ℤ, ⋂ n : ℕ, {ω | Loynes.pastSum (z ω) i n ≤ (b : ℝ)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h i
      obtain ⟨r, hr⟩ := h i
      obtain ⟨b, hb⟩ := exists_int_ge r
      exact ⟨b, fun n => (hr (Set.mem_range_self n)).trans hb⟩
    · intro h i
      obtain ⟨b, hb⟩ := h i
      exact ⟨(b : ℝ), by rintro _ ⟨n, rfl⟩; exact hb n⟩
  rw [hSet]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iUnion (fun b =>
    MeasurableSet.iInter (fun n => measurableSet_le (hPast i n) measurable_const)))

end ButterflyQueues.RoutedFifo

namespace ButterflyQueues.StationaryButterflyStep
open Butterfly
variable {dimension : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Good (input : Input dimension Ω μ) (stage : Fin dimension) (pair : Sample dimension Ω) : Prop :=
  ∀ address : Address dimension, ∀ port : Bool,
    BilateralSelection.Recurs (pair.2 address) port ∧
      ∀ i : ℤ, BddAbove (Set.range (Loynes.pastSum (increment input stage port pair address) i))

theorem measurableSet_good (input : Input dimension Ω μ) (stage : Fin dimension) :
    MeasurableSet {pair | Good input stage pair} := by
  have hOne (address : Address dimension) (port : Bool) : MeasurableSet
      {pair : Sample dimension Ω | BilateralSelection.Recurs (pair.2 address) port ∧
        ∀ i : ℤ, BddAbove
          (Set.range (Loynes.pastSum (increment input stage port pair address) i))} :=
    (BilateralSelection.measurableSet_recurs _ (fun i =>
      (measurable_pi_apply i).comp ((measurable_pi_apply address).comp measurable_snd)) port).inter
      (RoutedFifo.measurableSet_bounded_past _ (measurable_increment input stage port address))
  have hSet : {pair | Good input stage pair} = ⋂ address : Address dimension,
      ⋂ port : Bool, {pair : Sample dimension Ω | BilateralSelection.Recurs (pair.2 address) port ∧
        ∀ i : ℤ, BddAbove
          (Set.range (Loynes.pastSum (increment input stage port pair address) i))} := by
    ext pair
    simp [Good]
  rw [hSet]
  exact MeasurableSet.iInter (fun address => MeasurableSet.iInter (hOne address))

theorem good_timeShift (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) (hGood : Good input stage pair) (h : ℝ) :
    Good input stage (timeShift input stage h pair) := by
  intro address port
  refine ⟨BilateralSelection.recurs_shift (pair.2 address) port
    (offset input stage h pair.1 address) (hGood address port).1, ?_⟩
  have hArrival : (merged input stage (input.timeShift h pair.1) address).time =
      fun j => (merged input stage pair.1 address).time
        (j + offset input stage h pair.1 address) + h :=
    funext (merged_covariance input stage h pair.1 address)
  have hIncrement : increment input stage port (timeShift input stage h pair) address =
      fun j => increment input stage port pair address
        (j + offset input stage h pair.1 address) := by
    change RoutedFifo.increment
      (merged input stage (input.timeShift h pair.1) address).time
      (StationaryRouting.shift (pair.2 address) (offset input stage h pair.1 address)) port = _
    rw [hArrival, RoutedFifo.increment_relabel_translate]
    rfl
  intro i
  have hPast : Loynes.pastSum
      (increment input stage port (timeShift input stage h pair) address) i =
      Loynes.pastSum (increment input stage port pair address)
        (i + offset input stage h pair.1 address) := by
    funext n
    rw [hIncrement]
    unfold Loynes.pastSum
    apply Finset.sum_congr rfl
    intro j _
    change increment input stage port pair address
      (i - 1 - (j : ℤ) + offset input stage h pair.1 address) = _
    congr 1
    omega
  rw [hPast]
  exact (hGood address port).2 _

theorem ae_good [IsProbabilityMeasure μ] (input : Input dimension Ω μ) (stage : Fin dimension)
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (hRates : ∀ᵐ ω ∂μ, OutputRates input rate p ω) :
    ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair := by
  have hDrift := backward_drift_of_output_rates input stage hr p hp hp' hLoad hRates
  have hMarks := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address dimension) p)
  filter_upwards [hDrift, hMarks] with pair hPair hMark
  intro address port
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  refine ⟨⟨routing_infinite_of_density _ _ hPositive ((hMark address).2.1 port),
    routing_infinite_of_density _ _ hPositive ((hMark address).2.2 port)⟩, ?_⟩
  intro i
  exact Loynes.pastSum_bounded _ _ (hPair address port i)

abbrev GoodSample (input : Input dimension Ω μ) (stage : Fin dimension) :=
  {pair : Sample dimension Ω // Good input stage pair}

noncomputable def goodLaw (input : Input dimension Ω μ) (stage : Fin dimension) (p : unitInterval) :
    Measure (GoodSample input stage) :=
  FullMeasureSubtype.law (sampleLaw p μ) {pair | Good input stage pair}

theorem goodLaw_probability [IsProbabilityMeasure μ] (input : Input dimension Ω μ)
    (stage : Fin dimension) (p : unitInterval)
    (hFull : ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair) :
    IsProbabilityMeasure (goodLaw input stage p) := by
  have hSample : IsProbabilityMeasure (sampleLaw (dimension := dimension) p μ) := by
    unfold sampleLaw
    infer_instance
  exact FullMeasureSubtype.law_probability (measurableSet_good input stage) hFull

noncomputable def regularOutput (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : GoodSample input stage) (address : Address dimension) (port : Bool) :
    TwoSidedMerge.Stream :=
  TwoSidedMerge.ofSeparated (indexedOutput input stage pair.val address port)
    (RoutedFifo.separated_selectedDeparture (merged input stage pair.val.1 address).time
      (pair.val.2 address) port (pair.property address port).2 (pair.property address port).1)

noncomputable def goodTimeShift (input : Input dimension Ω μ) (stage : Fin dimension) (h : ℝ) :
    GoodSample input stage → GoodSample input stage :=
  FullMeasureSubtype.lift (s := {pair | Good input stage pair}) (timeShift input stage h)
    (fun pair hPair => good_timeShift input stage pair hPair h)

/-- A genuine next-layer input: its sample space contains only regular paths,
and its probability law and real-time shift are inherited without conditioning
on an event of probability less than one. -/
noncomputable def regularOutputInput [IsProbabilityMeasure μ] (input : Input dimension Ω μ)
    (stage : Fin dimension) (p : unitInterval)
    (hFull : ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair) :
    Input dimension (GoodSample input stage) (goodLaw input stage p) where
  output := regularOutput input stage
  measurable_time address port i :=
    (measurable_indexedOutput input stage address port i).comp measurable_subtypeVal
  timeShift := goodTimeShift input stage
  preserving h := FullMeasureSubtype.lift_preserving (measurableSet_good input stage) hFull
    (timeShift input stage h) (timeShift_preserving input stage p h)
      (fun pair hPair => good_timeShift input stage pair hPair h)
  offset h pair address port := outputOffset input stage h pair.val address port
  measurable_offset h address port :=
    (measurable_outputOffset input stage h address port).comp measurable_subtypeVal
  covariance h pair address port i :=
    indexedOutput_covariance input stage pair.val h address port (pair.property address port).1 i

theorem regularOutputInput_rates [IsProbabilityMeasure μ] (input : Input dimension Ω μ)
    (stage : Fin dimension) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (hRates : ∀ᵐ ω ∂μ, OutputRates input rate p ω)
    (hFull : ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair) :
    ∀ᵐ pair ∂goodLaw input stage p,
      OutputRates (regularOutputInput input stage p hFull) rate p pair := by
  have hResult := (FullMeasureSubtype.inclusion_preserving (measurableSet_good input stage)
    hFull).quasiMeasurePreserving.ae
      (regular_output_of_output_rates input stage hr p hp hp' hLoad hRates)
  filter_upwards [hResult] with pair hPair
  intro address port i
  obtain ⟨stream, hTime, _, hMean⟩ := hPair address port
  have h := hMean i
  rw [hTime] at h
  exact h

end ButterflyQueues.StationaryButterflyStep
