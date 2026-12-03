module
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.IdentDistrib
public import ButterflyQueues.TwoSidedFifo

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Merging two bilateral event streams

Events retain their incoming-port and input-label identities. They are ordered
by time, then by port and input label to retain simultaneous events. Local
finiteness and unbounded past/future make this order isomorphic to the integers.
The resulting enumeration is a chronological merge containing every event
exactly once. The merged counting measure is measurable and preserves joint
real-time stationarity. The measurable, shift-covariant pointed enumeration used for composing
queue inputs is constructed in `MeasurableMerge.lean`.
-/

@[expose] public section
open MeasureTheory
open ProbabilityTheory

namespace ButterflyQueues.TwoSidedMerge

structure Stream where
  time : ℤ → ℝ
  ordered : Monotone time
  locallyFinite : ∀ lo hi : ℝ, Set.Finite {i | lo ≤ time i ∧ time i ≤ hi}
  past : ∀ t : ℝ, ∃ i : ℤ, time i < t
  future : ∀ t : ℝ, ∃ i : ℤ, t < time i

/-- Turn a backward-stable, ordered arrival sequence with no finite future
accumulation into a regular bilateral stream. Local finiteness is derived. -/
def ofStableArrivals (arrival : ℤ → ℝ) (hOrdered : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival)
    (hFuture : Filter.Tendsto (fun n : ℕ => arrival (n : ℤ)) Filter.atTop Filter.atTop) :
    Stream := by
  have hPast : ∀ t : ℝ, ∃ i : ℤ, arrival i < t := by
    intro t
    obtain ⟨n, hn⟩ := ((Filter.tendsto_atBot.mp (hStable 0)) (t - arrival 0 - 1)).exists
    rw [TwoSidedFifo.pastSum_eq] at hn
    simp only [zero_sub] at hn
    refine ⟨-(n : ℤ), ?_⟩
    have hNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hFuture' : ∀ t : ℝ, ∃ i : ℤ, t < arrival i := by
    intro t
    obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp hFuture) (t + 1)).exists
    exact ⟨(n : ℤ), by linarith⟩
  refine ⟨arrival, hOrdered, ?_, hPast, hFuture'⟩
  intro lo hi
  obtain ⟨past, hP⟩ := hPast lo
  obtain ⟨future, hF⟩ := hFuture' hi
  apply (Set.finite_Icc past future).subset
  intro i hI
  constructor
  · by_contra h
    have hLe := hOrdered (show i ≤ past by omega)
    have hLo : lo ≤ arrival i := hI.1
    linarith
  · by_contra h
    have hLe := hOrdered (show future ≤ i by omega)
    have hHi : arrival i ≤ hi := hI.2
    linarith

/-- The all-time FIFO output is again a regular bilateral event stream. -/
noncomputable def fifo (stream : Stream) (hStable : TwoSidedFifo.BackwardStable stream.time) :
    Stream := by
  apply ofStableArrivals (TwoSidedFifo.departure stream.time)
  · apply monotone_int_of_le_succ
    intro i
    have h := TwoSidedFifo.departure_succ_ge stream.time hStable i
    linarith
  · exact TwoSidedFifo.departure_backwardStable stream.time hStable
  · apply Filter.tendsto_atTop.mpr
    intro bound
    obtain ⟨i, hi⟩ := stream.future bound
    let N := i.toNat
    have hI : i ≤ (N : ℤ) := Int.self_le_toNat i
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hN : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hArrive := stream.ordered (hI.trans hN)
    have hDepart := TwoSidedFifo.arrival_add_one_le_departure stream.time hStable (n : ℤ)
    linarith

def eventTime (left right : Stream) (label : Bool × ℤ) : ℝ :=
  if label.1 then right.time label.2 else left.time label.2

def Event (left right : Stream) :=
  {key : ℝ ×ₗ (Bool ×ₗ ℤ) //
    (ofLex key).1 = eventTime left right (ofLex (ofLex key).2)}

noncomputable instance (left right : Stream) : LinearOrder (Event left right) :=
  inferInstanceAs (LinearOrder {key : ℝ ×ₗ (Bool ×ₗ ℤ) //
    (ofLex key).1 = eventTime left right (ofLex (ofLex key).2)})

def label {left right : Stream} (event : Event left right) : Bool × ℤ :=
  ofLex (ofLex event.val).2

def time {left right : Stream} (event : Event left right) : ℝ := (ofLex event.val).1

def ofLabel (left right : Stream) (index : Bool × ℤ) : Event left right :=
  ⟨toLex (eventTime left right index, toLex index), by rfl⟩

@[simp] theorem label_ofLabel (left right : Stream) (index : Bool × ℤ) :
    label (ofLabel left right index) = index := by rfl

@[simp] theorem time_ofLabel (left right : Stream) (index : Bool × ℤ) :
    time (ofLabel left right index) = eventTime left right index := by rfl

theorem ofLabel_label {left right : Stream} (event : Event left right) :
    ofLabel left right (label event) = event := by
  apply Subtype.ext
  apply ofLex.injective
  apply Prod.ext
  · exact event.property.symm
  · simp only [ofLabel, label, ofLex_toLex, toLex_ofLex]

def labelEquiv (left right : Stream) : Event left right ≃ Bool × ℤ where
  toFun := label
  invFun := ofLabel left right
  left_inv := ofLabel_label
  right_inv := label_ofLabel left right

theorem time_monotone (left right : Stream) : Monotone (@time left right) := by
  intro a b h
  exact Prod.Lex.monotone_fst a.val b.val h

theorem bounded_labels_finite (left right : Stream) (lo hi : ℝ) :
    Set.Finite {index : Bool × ℤ |
      lo ≤ eventTime left right index ∧ eventTime left right index ≤ hi} := by
  apply (((left.locallyFinite lo hi).image (fun i : ℤ => (false, i))).union
    ((right.locallyFinite lo hi).image (fun i : ℤ => (true, i)))).subset
  rintro ⟨port, i⟩ h
  cases port with
  | false => exact Or.inl ⟨i, h, rfl⟩
  | true => exact Or.inr ⟨i, h, rfl⟩

theorem bounded_events_finite (left right : Stream) (lo hi : ℝ) :
    Set.Finite {event : Event left right | lo ≤ time event ∧ time event ≤ hi} := by
  have h := Set.Finite.preimage (labelEquiv left right).injective.injOn
    (bounded_labels_finite left right lo hi)
  apply h.subset
  intro event hEvent
  change lo ≤ eventTime left right (label event) ∧ eventTime left right (label event) ≤ hi
  have hTime : time event = eventTime left right (label event) := event.property
  rw [← hTime]
  exact hEvent

noncomputable instance (left right : Stream) : LocallyFiniteOrder (Event left right) :=
  LocallyFiniteOrder.ofFiniteIcc (fun a b =>
    (bounded_events_finite left right (time a) (time b)).subset
      (fun _ h => ⟨time_monotone left right h.1, time_monotone left right h.2⟩))

instance (left right : Stream) : Nonempty (Event left right) := ⟨ofLabel left right (false, 0)⟩

instance (left right : Stream) : NoMaxOrder (Event left right) where
  exists_gt event := by
    obtain ⟨i, hi⟩ := left.future (time event)
    refine ⟨ofLabel left right (false, i), ?_⟩
    change event.val < (ofLabel left right (false, i)).val
    apply Prod.Lex.lt_iff.mpr
    exact Or.inl hi

instance (left right : Stream) : NoMinOrder (Event left right) where
  exists_lt event := by
    obtain ⟨i, hi⟩ := left.past (time event)
    refine ⟨ofLabel left right (false, i), ?_⟩
    change (ofLabel left right (false, i)).val < event.val
    apply Prod.Lex.lt_iff.mpr
    exact Or.inl hi

noncomputable def enumeration (left right : Stream) : ℤ ≃o Event left right := by
  letI := LinearLocallyFiniteOrder.succOrder (Event left right)
  letI := LinearLocallyFiniteOrder.predOrder (Event left right)
  exact orderIsoIntOfLinearSuccPredArch.symm

noncomputable def mergedTime (left right : Stream) (i : ℤ) : ℝ :=
  time (enumeration left right i)

/-- The labels are a bijection: both ports' events, including equal-time
events, occur exactly once in the merged chronological stream. -/
noncomputable def mergedLabels (left right : Stream) : ℤ ≃ Bool × ℤ :=
  (enumeration left right).toEquiv.trans (labelEquiv left right)

theorem mergedTime_eq (left right : Stream) (i : ℤ) :
    mergedTime left right i = eventTime left right (mergedLabels left right i) :=
  (enumeration left right i).property

noncomputable def merge (left right : Stream) : Stream where
  time := mergedTime left right
  ordered := (time_monotone left right).comp (enumeration left right).monotone
  locallyFinite := by
    intro lo hi
    exact Set.Finite.preimage (enumeration left right).injective.injOn
      (bounded_events_finite left right lo hi)
  past := by
    intro t
    obtain ⟨i, hi⟩ := left.past t
    obtain ⟨n, hn⟩ := (enumeration left right).surjective (ofLabel left right (false, i))
    refine ⟨n, ?_⟩
    change time (enumeration left right n) < t
    rw [hn, time_ofLabel]
    exact hi
  future := by
    intro t
    obtain ⟨i, hi⟩ := left.future t
    obtain ⟨n, hn⟩ := (enumeration left right).surjective (ofLabel left right (false, i))
    refine ⟨n, ?_⟩
    change t < time (enumeration left right n)
    rw [hn, time_ofLabel]
    exact hi

noncomputable def countingMeasure (stream : Stream) : Measure ℝ :=
  Measure.sum (fun i : ℤ => Measure.dirac (stream.time i))

/-- The merged point process is exactly the sum of its incoming point
processes. Equality includes multiplicities at coincident event times. -/
theorem countingMeasure_merge (left right : Stream) :
    countingMeasure (merge left right) = countingMeasure left + countingMeasure right := by
  change Measure.sum (fun i : ℤ => Measure.dirac (mergedTime left right i)) = _
  calc
    _ = Measure.sum (fun i : ℤ => Measure.dirac
        (eventTime left right (mergedLabels left right i))) := by
      congr 1
      funext i
      rw [mergedTime_eq]
    _ = Measure.sum (fun index : Bool × ℤ => Measure.dirac (eventTime left right index)) :=
      Measure.sum_comp_equiv (mergedLabels left right)
        (fun index : Bool × ℤ => Measure.dirac (eventTime left right index))
    _ = Measure.sum (fun port : Bool => Measure.sum
        (fun i : ℤ => Measure.dirac (eventTime left right (port, i)))) :=
      (Measure.sum_sum (fun (port : Bool) (i : ℤ) =>
        Measure.dirac (eventTime left right (port, i)))).symm
    _ = countingMeasure left + countingMeasure right := by
      rw [Measure.sum_bool]
      simp [eventTime, countingMeasure, add_comm]

theorem measurable_countingMeasure {Ω : Type*} [MeasurableSpace Ω]
    (stream : Ω → Stream) (hTime : ∀ i, Measurable (fun ω => (stream ω).time i)) :
    Measurable (fun ω => countingMeasure (stream ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simp only [countingMeasure, Measure.sum_apply _ hEvents]
  exact Measurable.tsum (fun i => (Measure.measurable_coe hEvents).comp
    (Measure.measurable_dirac.comp (hTime i)))

theorem measurable_merged_countingMeasure {Ω : Type*} [MeasurableSpace Ω]
    (left right : Ω → Stream)
    (hLeft : ∀ i, Measurable (fun ω => (left ω).time i))
    (hRight : ∀ i, Measurable (fun ω => (right ω).time i)) :
    Measurable (fun ω => countingMeasure (merge (left ω) (right ω))) := by
  simp_rw [countingMeasure_merge]
  exact (measurable_countingMeasure left hLeft).add (measurable_countingMeasure right hRight)

/-- Joint real-time stationarity passes through the actual chronological
merge. Independence between the incoming streams is not required. -/
theorem merged_countingMeasure_stationary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (left right : Ω → Stream)
    (hJoint : ∀ shift : ℝ, IdentDistrib
      (fun ω => ((countingMeasure (left ω)).map (fun t => shift + t),
        (countingMeasure (right ω)).map (fun t => shift + t)))
      (fun ω => (countingMeasure (left ω), countingMeasure (right ω))) μ μ)
    (shift : ℝ) :
    IdentDistrib
      (fun ω => (countingMeasure (merge (left ω) (right ω))).map (fun t => shift + t))
      (fun ω => countingMeasure (merge (left ω) (right ω))) μ μ := by
  have hF : (fun ω => (countingMeasure (merge (left ω) (right ω))).map
      (fun t => shift + t)) = fun ω =>
      (countingMeasure (left ω)).map (fun t => shift + t) +
      (countingMeasure (right ω)).map (fun t => shift + t) := by
    funext ω
    rw [countingMeasure_merge]
    exact Measure.map_add _ _ (f := fun t : ℝ => shift + t)
      (measurable_const.add measurable_id)
  have hG : (fun ω => countingMeasure (merge (left ω) (right ω))) =
      fun ω => countingMeasure (left ω) + countingMeasure (right ω) := by
    funext ω
    exact countingMeasure_merge _ _
  rw [hF, hG]
  exact (hJoint shift).comp (show Measurable
    (fun pair : Measure ℝ × Measure ℝ => pair.1 + pair.2) from
      measurable_fst.add measurable_snd)

end ButterflyQueues.TwoSidedMerge
