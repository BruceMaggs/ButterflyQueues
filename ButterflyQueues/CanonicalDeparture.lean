module
public import ButterflyQueues.SelectionRelabel
public import ButterflyQueues.SeparatedStream
public import ButterflyQueues.BilateralRates
public import Mathlib.MeasureTheory.Function.Floor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace ButterflyQueues.CanonicalDeparture

def bin (k : ℤ) : Set ℝ := Set.Ioc (k : ℝ) ((k : ℝ) + 1)
noncomputable def binOf (t : ℝ) : ℤ := ⌈t⌉ - 1

theorem mem_bin_iff (t : ℝ) (k : ℤ) : t ∈ bin k ↔ binOf t = k := by
  have h := Int.ceil_eq_iff (a := t) (z := k + 1)
  simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right] at h
  change ((k : ℝ) < t ∧ t ≤ (k : ℝ) + 1) ↔ ⌈t⌉ - 1 = k
  rw [sub_eq_iff_eq_add]
  exact h.symm

theorem measurableSet_bin (k : ℤ) : MeasurableSet (bin k) := measurableSet_Ioc

noncomputable def occupied (points : Measure ℝ) (k : ℤ) : Bool :=
  if 0 < points (bin k) then true else false

theorem measurable_occupied (k : ℤ) : Measurable (fun points => occupied points k) := by
  unfold occupied
  exact Measurable.ite (measurableSet_lt measurable_const
    (Measure.measurable_coe (measurableSet_bin k))) measurable_const measurable_const

noncomputable def residual (k : ℤ) (t : ℝ) : ℝ≥0∞ :=
  (bin k).indicator (fun t => ENNReal.ofReal (t - (k : ℝ))) t

theorem measurable_residual (k : ℤ) : Measurable (residual k) :=
  (measurable_id.sub measurable_const).ennreal_ofReal.indicator (measurableSet_bin k)

noncomputable def eventInBin (points : Measure ℝ) (k : ℤ) : ℝ :=
  (∫⁻ t, residual k t ∂points).toReal + (k : ℝ)

theorem measurable_eventInBin (k : ℤ) : Measurable (fun points => eventInBin points k) :=
  ((Measure.measurable_lintegral (measurable_residual k)).ennreal_toReal).add measurable_const

noncomputable def enumerate (points : Measure ℝ) (i : ℤ) : ℝ :=
  eventInBin points (BilateralSelection.index (occupied points) true i)

theorem measurable_enumerate (i : ℤ) : Measurable (fun points => enumerate points i) := by
  exact BilateralSelection.measurable_integer_eval (fun points => eventInBin points)
    measurable_eventInBin _
      (BilateralSelection.measurable_index occupied measurable_occupied true i)

theorem binOf_strictMono (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival) :
    StrictMono (fun i => binOf (arrival i)) := by
  apply strictMono_int_of_lt_succ
  intro i
  have h := Int.ceil_mono (hSep i)
  rw [Int.ceil_add_one] at h
  unfold binOf
  omega

theorem occupied_count_iff (stream : TwoSidedMerge.Stream) (k : ℤ) :
    occupied (TwoSidedMerge.countingMeasure stream) k = true ↔ ∃ j, binOf (stream.time j) = k := by
  have hBool : occupied (TwoSidedMerge.countingMeasure stream) k = true ↔
      0 < TwoSidedMerge.countingMeasure stream (bin k) := by simp [occupied]
  rw [hBool, pos_iff_ne_zero]
  simp only [TwoSidedMerge.countingMeasure, Measure.sum_apply _ (measurableSet_bin k),
    Measure.dirac_apply' _ (measurableSet_bin k)]
  simp [tsum_eq_zero_iff, mem_bin_iff]

theorem eventInBin_count (stream : TwoSidedMerge.Stream)
    (hSep : TwoSidedMerge.Separated stream.time) (j : ℤ) :
    eventInBin (TwoSidedMerge.countingMeasure stream) (binOf (stream.time j)) = stream.time j := by
  let k := binOf (stream.time j)
  have hMem : stream.time j ∈ bin k := (mem_bin_iff _ _).mpr rfl
  have hOther (i : ℤ) (hi : i ≠ j) : stream.time i ∉ bin k := by
    intro h
    have hEq := (mem_bin_iff _ _).mp h
    exact hi ((binOf_strictMono stream.time hSep).injective hEq)
  have hIntegral : (∫⁻ t, residual k t ∂TwoSidedMerge.countingMeasure stream) =
      ENNReal.ofReal (stream.time j - (k : ℝ)) := by
    rw [TwoSidedMerge.countingMeasure, lintegral_sum_measure]
    simp only [lintegral_dirac' _ (measurable_residual k)]
    rw [tsum_eq_single j]
    · simp [residual, hMem]
    · intro i hi
      simp [residual, hOther i hi]
  change (∫⁻ t, residual k t ∂TwoSidedMerge.countingMeasure stream).toReal + (k : ℝ) = _
  rw [hIntegral, ENNReal.toReal_ofReal (sub_nonneg.mpr hMem.1.le)]
  ring

theorem occupied_recurs (stream : TwoSidedMerge.Stream) :
    BilateralSelection.Recurs (occupied (TwoSidedMerge.countingMeasure stream)) true := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j, hj⟩ := stream.future ((N : ℝ) + 2)
    have hMem := (mem_bin_iff (stream.time j) (binOf (stream.time j))).mpr rfl
    have hK : (N : ℤ) < binOf (stream.time j) := by
      have h : (N : ℝ) < (binOf (stream.time j) : ℝ) := by
        have hU := hMem.2
        linarith
      exact_mod_cast h
    refine ⟨(binOf (stream.time j)).toNat, ?_, by omega⟩
    change occupied (TwoSidedMerge.countingMeasure stream)
      (((binOf (stream.time j)).toNat : ℕ) : ℤ) = true
    rw [Int.toNat_of_nonneg (by omega)]
    exact (occupied_count_iff stream _).mpr ⟨j, rfl⟩
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j, hj⟩ := stream.past (-(N : ℝ) - 1)
    have hMem := (mem_bin_iff (stream.time j) (binOf (stream.time j))).mpr rfl
    have hK : binOf (stream.time j) < -(N : ℤ) - 1 := by
      have h : (binOf (stream.time j) : ℝ) < -(N : ℝ) - 1 := hMem.1.trans hj
      exact_mod_cast h
    let n := (-1 - binOf (stream.time j)).toNat
    have hN : -1 - (n : ℤ) = binOf (stream.time j) := by dsimp [n]; omega
    refine ⟨n, ?_, by dsimp [n]; omega⟩
    change occupied (TwoSidedMerge.countingMeasure stream) (-1 - (n : ℤ)) = true
    rw [hN]
    exact (occupied_count_iff stream _).mpr ⟨j, rfl⟩

noncomputable def points (arrival : ℤ → ℝ) : Measure ℝ :=
  Measure.sum (fun i : ℤ => Measure.dirac (arrival i))

noncomputable def normalizationOffset (arrival : ℤ → ℝ) : ℤ :=
  -BilateralSelection.selectedRank (occupied (points arrival)) true (binOf (arrival 0))

/-- Canonical enumeration recovers every unit-separated bilateral stream
up to a single integer change of labels. -/
theorem enumerate_count (stream : TwoSidedMerge.Stream)
    (hSep : TwoSidedMerge.Separated stream.time) (i : ℤ) :
    enumerate (TwoSidedMerge.countingMeasure stream) i =
      stream.time (i + normalizationOffset stream.time) := by
  let marks := occupied (TwoSidedMerge.countingMeasure stream)
  have hRec := occupied_recurs stream
  let f : ℤ → ℤ := fun j => BilateralSelection.selectedRank marks true (binOf (stream.time j))
  have hIndex (j : ℤ) : BilateralSelection.index marks true (f j) = binOf (stream.time j) :=
    BilateralSelection.index_selectedRank marks true _
      ((occupied_count_iff stream _).mpr ⟨j, rfl⟩)
  have hStrict : StrictMono f := by
    intro a b hab
    apply (BilateralSelection.index_strictMono marks true hRec).lt_iff_lt.mp
    rw [hIndex, hIndex]
    exact binOf_strictMono stream.time hSep hab
  have hOnto : Function.Surjective f := by
    intro j
    obtain ⟨k, hk⟩ := (occupied_count_iff stream _).mp
      (BilateralSelection.index_mem marks true hRec j)
    refine ⟨k, ?_⟩
    change BilateralSelection.selectedRank marks true (binOf (stream.time k)) = j
    rw [hk, BilateralSelection.selectedRank_index marks true hRec]
  let e : ℤ ≃o ℤ := hStrict.orderIsoOfSurjective f hOnto
  have hE := TwoSidedMerge.int_orderIso_apply e (i - f 0)
  change f (i - f 0) = i - f 0 + f 0 at hE
  rw [sub_add_cancel] at hE
  have hBin := hIndex (i - f 0)
  rw [hE] at hBin
  change eventInBin (TwoSidedMerge.countingMeasure stream)
    (BilateralSelection.index marks true i) = _
  rw [hBin, eventInBin_count stream hSep]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_points (arrival : Ω → ℤ → ℝ)
    (hArrival : ∀ i, Measurable (fun ω => arrival ω i)) :
    Measurable (fun ω => points (arrival ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simp only [points, Measure.sum_apply _ hEvents]
  exact Measurable.tsum (fun i => (Measure.measurable_coe hEvents).comp
    (Measure.measurable_dirac.comp (hArrival i)))

theorem measurable_normalizationOffset (arrival : Ω → ℤ → ℝ)
    (hArrival : ∀ i, Measurable (fun ω => arrival ω i)) :
    Measurable (fun ω => normalizationOffset (arrival ω)) := by
  have hMarks (i : ℤ) : Measurable (fun ω => occupied (points (arrival ω)) i) :=
    (measurable_occupied i).comp (measurable_points arrival hArrival)
  have hBin : Measurable (fun ω => binOf (arrival ω 0)) :=
    (hArrival 0).ceil.sub measurable_const
  exact (BilateralSelection.measurable_integer_eval
    (fun ω => BilateralSelection.selectedRank (occupied (points (arrival ω))) true)
    (BilateralSelection.measurable_selectedRank _ hMarks true) _ hBin).neg

theorem enumerate_points (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival) (i : ℤ) :
    enumerate (points arrival) i = arrival (i + normalizationOffset arrival) :=
  enumerate_count (TwoSidedMerge.ofSeparated arrival hSep) hSep i

theorem points_enumerate (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival) :
    points (enumerate (points arrival)) = points arrival := by
  have hTime : enumerate (points arrival) = fun i => arrival (i + normalizationOffset arrival) :=
    funext (enumerate_points arrival hSep)
  rw [hTime]
  change Measure.sum (fun i => Measure.dirac (arrival (i + normalizationOffset arrival))) =
    Measure.sum (fun i => Measure.dirac (arrival i))
  exact Measure.sum_comp_equiv (OrderIso.addRight (normalizationOffset arrival)).toEquiv
    (fun i => Measure.dirac (arrival i))

theorem points_translate (arrival : ℤ → ℝ) (h : ℝ) :
    points (fun i => arrival i + h) = (points arrival).map (fun t => t + h) := by
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  unfold points
  rw [Measure.map_sum hMap.aemeasurable]
  simp only [Measure.map_dirac' hMap]

theorem separated_translate (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival) (h : ℝ) :
    TwoSidedMerge.Separated (fun i => arrival i + h) := by
  intro i
  have hi := hSep i
  change arrival i + h + 1 ≤ arrival (i + 1) + h
  linarith

theorem enumerate_separated (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival) :
    TwoSidedMerge.Separated (enumerate (points arrival)) := by
  intro i
  rw [enumerate_points arrival hSep, enumerate_points arrival hSep]
  rw [show i + 1 + normalizationOffset arrival = i + normalizationOffset arrival + 1 by omega]
  exact hSep _

theorem enumerate_translate (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival)
    (h : ℝ) (i : ℤ) :
    enumerate ((points arrival).map (fun t => t + h)) i =
      arrival (i + normalizationOffset (fun j => arrival j + h)) + h := by
  rw [← points_translate, enumerate_points _ (separated_translate arrival hSep h)]

theorem enumerate_past_average (arrival : ℤ → ℝ) (hSep : TwoSidedMerge.Separated arrival)
    (mean : ℝ)
    (hMean : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ)) atTop (𝓝 mean))
    (i : ℤ) :
    Tendsto (fun n : ℕ => enumerate (points arrival) (i - (n : ℤ)) / (n : ℝ)) atTop (𝓝 mean) := by
  apply (hMean (i + normalizationOffset arrival)).congr'
  apply Eventually.of_forall
  intro n
  change arrival (i + normalizationOffset arrival - (n : ℤ)) / (n : ℝ) =
    enumerate (points arrival) (i - (n : ℤ)) / (n : ℝ)
  rw [enumerate_points arrival hSep]
  congr 2
  omega

theorem measurableSet_separated (arrival : Ω → ℤ → ℝ)
    (hArrival : ∀ i, Measurable (fun ω => arrival ω i)) :
    MeasurableSet {ω | TwoSidedMerge.Separated (arrival ω)} := by
  have hSet : {ω | TwoSidedMerge.Separated (arrival ω)} =
      ⋂ i : ℤ, {ω | arrival ω i + 1 ≤ arrival ω (i + 1)} := by
    ext ω
    simp [TwoSidedMerge.Separated]
  rw [hSet]
  exact MeasurableSet.iInter (fun i => measurableSet_le
    ((hArrival i).add measurable_const) (hArrival (i + 1)))

end ButterflyQueues.CanonicalDeparture
