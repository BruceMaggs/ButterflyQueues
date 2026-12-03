module
public import ButterflyQueues.TwoSidedMerge
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Set.OrderIso

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory

namespace ButterflyQueues.TwoSidedMerge

noncomputable def intervalLabels (left right : Stream) (a b : Bool × ℤ) : Set (Bool × ℤ) :=
  {index | ofLabel left right a < ofLabel left right index ∧
    ofLabel left right index ≤ ofLabel left right b}

noncomputable def rank (left right : Stream) (index : Bool × ℤ) : ℤ :=
  ((intervalLabels left right (false, 0) index).ncard : ℤ) -
    ((intervalLabels left right index (false, 0)).ncard : ℤ)

theorem intervalLabels_eq_image (left right : Stream) (a b : Bool × ℤ) :
    intervalLabels left right a b = (mergedLabels left right) ''
      Set.Ioc ((enumeration left right).symm (ofLabel left right a))
        ((enumeration left right).symm (ofLabel left right b)) := by
  ext index
  constructor
  · intro h
    refine ⟨(enumeration left right).symm (ofLabel left right index), ?_, ?_⟩
    · exact ⟨(enumeration left right).symm.strictMono h.1,
        (enumeration left right).symm.monotone h.2⟩
    · simp [mergedLabels, labelEquiv]
  · rintro ⟨n, hn, rfl⟩
    have hLabel : ofLabel left right (mergedLabels left right n) =
        enumeration left right n := ofLabel_label _
    change ofLabel left right a < _ ∧ _ ≤ ofLabel left right b
    rw [hLabel]
    exact ⟨by simpa using (enumeration left right).strictMono hn.1,
      by simpa using (enumeration left right).monotone hn.2⟩

theorem intervalLabels_ncard (left right : Stream) (a b : Bool × ℤ) :
    (intervalLabels left right a b).ncard =
      ((enumeration left right).symm (ofLabel left right b) -
        (enumeration left right).symm (ofLabel left right a)).toNat := by
  rw [intervalLabels_eq_image, Set.ncard_image_of_injective _
    (mergedLabels left right).injective, ← Finset.coe_Ioc,
    Set.ncard_coe_finset, Int.card_Ioc]

theorem rank_eq (left right : Stream) (index : Bool × ℤ) :
    rank left right index = (enumeration left right).symm (ofLabel left right index) -
      (enumeration left right).symm (ofLabel left right (false, 0)) := by
  unfold rank
  rw [intervalLabels_ncard, intervalLabels_ncard]
  omega

/-- Anchor the merge at label zero of the left input. -/
noncomputable def pointedEnumeration (left right : Stream) : ℤ ≃o Event left right :=
  (OrderIso.addRight ((enumeration left right).symm (ofLabel left right (false, 0)))).trans
    (enumeration left right)

noncomputable def pointedLabels (left right : Stream) : ℤ ≃ Bool × ℤ :=
  (pointedEnumeration left right).toEquiv.trans (labelEquiv left right)

@[simp] theorem rank_pointedLabels (left right : Stream) (i : ℤ) :
    rank left right (pointedLabels left right i) = i := by
  rw [rank_eq]
  have hLabel : ofLabel left right (pointedLabels left right i) =
      pointedEnumeration left right i := ofLabel_label _
  rw [hLabel]
  simp [pointedEnumeration]

theorem pointedLabels_eq_iff (left right : Stream) (i : ℤ) (index : Bool × ℤ) :
    pointedLabels left right i = index ↔ rank left right index = i := by
  constructor
  · rintro rfl
    exact rank_pointedLabels left right i
  · intro h
    obtain ⟨j, rfl⟩ := (pointedLabels left right).surjective index
    have hj := rank_pointedLabels left right j
    have : j = i := hj.symm.trans h
    subst j
    rfl

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurableSet_label_lt (left right : Ω → Stream)
    (hLeft : ∀ i, Measurable (fun ω => (left ω).time i))
    (hRight : ∀ i, Measurable (fun ω => (right ω).time i)) (a b : Bool × ℤ) :
    MeasurableSet {ω | ofLabel (left ω) (right ω) a < ofLabel (left ω) (right ω) b} := by
  have hTime (index : Bool × ℤ) :
      Measurable (fun ω => eventTime (left ω) (right ω) index) := by
    cases index with
    | mk port i => cases port <;> first | exact hLeft i | exact hRight i
  have hSet : {ω | ofLabel (left ω) (right ω) a < ofLabel (left ω) (right ω) b} =
      {ω | eventTime (left ω) (right ω) a < eventTime (left ω) (right ω) b} ∪
      ({ω | eventTime (left ω) (right ω) a = eventTime (left ω) (right ω) b} ∩
        {ω : Ω | toLex a < toLex b}) := by
    ext ω
    exact Prod.Lex.lt_iff
  rw [hSet]
  exact (measurableSet_lt (hTime a) (hTime b)).union
    ((measurableSet_eq_fun (hTime a) (hTime b)).inter (by
      by_cases h : toLex a < toLex b <;> simp [h]))

theorem measurable_rank (left right : Ω → Stream)
    (hLeft : ∀ i, Measurable (fun ω => (left ω).time i))
    (hRight : ∀ i, Measurable (fun ω => (right ω).time i)) (index : Bool × ℤ) :
    Measurable (fun ω => rank (left ω) (right ω) index) := by
  have hInterval (a b : Bool × ℤ) :
      Measurable (fun ω => intervalLabels (left ω) (right ω) a b) := by
    apply measurable_set_iff.mpr
    intro j
    apply measurableSet_setOfPred.mp
    have hSet : {ω | j ∈ intervalLabels (left ω) (right ω) a b} =
        {ω | ofLabel (left ω) (right ω) a < ofLabel (left ω) (right ω) j} ∩
        {ω | ofLabel (left ω) (right ω) b < ofLabel (left ω) (right ω) j}ᶜ := by
      ext ω
      simp [intervalLabels]
    rw [hSet]
    exact (measurableSet_label_lt left right hLeft hRight a j).inter
      (measurableSet_label_lt left right hLeft hRight b j).compl
  exact ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
    (measurable_ncard.comp (hInterval (false, 0) index))).sub
    ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
      (measurable_ncard.comp (hInterval index (false, 0))))

theorem measurable_pointedLabels (left right : Ω → Stream)
    (hLeft : ∀ i, Measurable (fun ω => (left ω).time i))
    (hRight : ∀ i, Measurable (fun ω => (right ω).time i)) (i : ℤ) :
    Measurable (fun ω => pointedLabels (left ω) (right ω) i) := by
  apply measurable_to_countable'
  intro index
  have hSet : {ω | pointedLabels (left ω) (right ω) i = index} =
      {ω | rank (left ω) (right ω) index = i} := by
    ext ω
    exact pointedLabels_eq_iff _ _ _ _
  change MeasurableSet {ω | pointedLabels (left ω) (right ω) i = index}
  rw [hSet]
  exact (measurableSet_singleton i).preimage (measurable_rank left right hLeft hRight index)

noncomputable def pointedMerge (left right : Stream) : Stream where
  time i := time (pointedEnumeration left right i)
  ordered := (time_monotone left right).comp (pointedEnumeration left right).monotone
  locallyFinite lo hi := Set.Finite.preimage (pointedEnumeration left right).injective.injOn
    (bounded_events_finite left right lo hi)
  past t := by
    obtain ⟨i, hi⟩ := left.past t
    obtain ⟨n, hn⟩ := (pointedEnumeration left right).surjective (ofLabel left right (false, i))
    exact ⟨n, by simpa only [hn, time_ofLabel, eventTime, Bool.false_eq_true, ↓reduceIte] using hi⟩
  future t := by
    obtain ⟨i, hi⟩ := left.future t
    obtain ⟨n, hn⟩ := (pointedEnumeration left right).surjective (ofLabel left right (false, i))
    exact ⟨n, by simpa only [hn, time_ofLabel, eventTime, Bool.false_eq_true, ↓reduceIte] using hi⟩

theorem measurable_pointedMerge_time (left right : Ω → Stream)
    (hLeft : ∀ i, Measurable (fun ω => (left ω).time i))
    (hRight : ∀ i, Measurable (fun ω => (right ω).time i)) (i : ℤ) :
    Measurable (fun ω => (pointedMerge (left ω) (right ω)).time i) := by
  have hEval : Measurable (fun pair : (Bool × ℤ) × Ω =>
      eventTime (left pair.2) (right pair.2) pair.1) := by
    apply measurable_from_prod_countable_right
    rintro ⟨port, j⟩
    cases port <;> first | exact hLeft j | exact hRight j
  have hTime (ω : Ω) : (pointedMerge (left ω) (right ω)).time i =
      eventTime (left ω) (right ω) (pointedLabels (left ω) (right ω) i) :=
    (pointedEnumeration (left ω) (right ω) i).property
  simp_rw [hTime]
  exact hEval.comp ((measurable_pointedLabels left right hLeft hRight i).prodMk measurable_id)

theorem countingMeasure_pointedMerge (left right : Stream) :
    countingMeasure (pointedMerge left right) = countingMeasure left + countingMeasure right := by
  change Measure.sum (fun i : ℤ => Measure.dirac (time (pointedEnumeration left right i))) = _
  have hTime : (fun i : ℤ => time (pointedEnumeration left right i)) =
      fun i => eventTime left right (pointedLabels left right i) :=
    funext (fun i => (pointedEnumeration left right i).property)
  simp_rw [congrFun hTime]
  trans Measure.sum (fun index : Bool × ℤ => Measure.dirac (eventTime left right index))
  · exact Measure.sum_comp_equiv (pointedLabels left right)
      (fun index => Measure.dirac (eventTime left right index))
  trans Measure.sum (fun port : Bool => Measure.sum
    (fun i : ℤ => Measure.dirac (eventTime left right (port, i))))
  · exact (Measure.sum_sum (fun (port : Bool) (i : ℤ) =>
      Measure.dirac (eventTime left right (port, i)))).symm
  rw [Measure.sum_bool]
  simp [countingMeasure, eventTime, add_comm]

def labelShift (offset : Bool → ℤ) (index : Bool × ℤ) : Bool × ℤ :=
  (index.1, index.2 + offset index.1)

def labelShiftEquiv (offset : Bool → ℤ) : (Bool × ℤ) ≃ (Bool × ℤ) where
  toFun := labelShift offset
  invFun index := (index.1, index.2 - offset index.1)
  left_inv := by rintro ⟨port, i⟩; simp [labelShift]
  right_inv := by rintro ⟨port, i⟩; simp [labelShift]

theorem labelShift_le (offset : Bool → ℤ) (a b : Bool × ℤ) :
    toLex (labelShift offset a) ≤ toLex (labelShift offset b) ↔ toLex a ≤ toLex b := by
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  cases a <;> cases b <;> simp [labelShift, Prod.Lex.le_iff]

noncomputable def eventShift (left right newLeft newRight : Stream) (h : ℝ)
    (offset : Bool → ℤ)
    (hTime : ∀ index, eventTime newLeft newRight index =
      eventTime left right (labelShift offset index) + h) :
    Event newLeft newRight ≃o Event left right where
  toEquiv := (labelEquiv newLeft newRight).trans
    ((labelShiftEquiv offset).trans (labelEquiv left right).symm)
  map_rel_iff' := by
    intro a b
    change ofLabel left right (labelShift offset (label a)) ≤
      ofLabel left right (labelShift offset (label b)) ↔ a ≤ b
    rw [← ofLabel_label a, ← ofLabel_label b]
    change (toLex (eventTime left right (labelShift offset (label a)),
        toLex (labelShift offset (label a))) ≤
      toLex (eventTime left right (labelShift offset (label b)),
        toLex (labelShift offset (label b)))) ↔ _
    change _ ↔ (toLex (eventTime newLeft newRight (label a), toLex (label a)) ≤
      toLex (eventTime newLeft newRight (label b), toLex (label b)))
    have hLabel := labelShift_le offset (label a) (label b)
    simp only [Prod.Lex.le_iff, ofLex_toLex] at hLabel
    simp only [Prod.Lex.le_iff, ofLex_toLex, hTime,
      add_lt_add_iff_right, add_left_inj]
    rw [hLabel]

theorem int_orderIso_apply (e : ℤ ≃o ℤ) (i : ℤ) : e i = i + e 0 := by
  have hSucc (j : ℤ) : e (j + 1) = e j + 1 := by
    simpa using e.map_succ j
  induction i using Int.induction_on with
  | zero => simp
  | succ i hi => rw [hSucc, hi]; omega
  | pred i hi =>
    have hs := hSucc (-(i : ℤ) - 1)
    rw [sub_add_cancel, hi] at hs
    omega

noncomputable def mergeOffset (left right newLeft newRight : Stream) (h : ℝ)
    (offset : Bool → ℤ)
    (hTime : ∀ index, eventTime newLeft newRight index =
      eventTime left right (labelShift offset index) + h) : ℤ :=
  ((pointedEnumeration newLeft newRight).trans
    ((eventShift left right newLeft newRight h offset hTime).trans
      (pointedEnumeration left right).symm)) 0

theorem pointedMerge_covariance (left right newLeft newRight : Stream) (h : ℝ)
    (offset : Bool → ℤ)
    (hTime : ∀ index, eventTime newLeft newRight index =
      eventTime left right (labelShift offset index) + h) (i : ℤ) :
    (pointedMerge newLeft newRight).time i =
      (pointedMerge left right).time
        (i + mergeOffset left right newLeft newRight h offset hTime) + h := by
  let e := (pointedEnumeration newLeft newRight).trans
    ((eventShift left right newLeft newRight h offset hTime).trans
      (pointedEnumeration left right).symm)
  have hE := int_orderIso_apply e i
  change e i = i + mergeOffset left right newLeft newRight h offset hTime at hE
  have hEvent := congrArg (pointedEnumeration left right) hE
  simp only [e, OrderIso.trans_apply, OrderIso.apply_symm_apply] at hEvent
  change eventShift left right newLeft newRight h offset hTime
      (pointedEnumeration newLeft newRight i) = _ at hEvent
  have hTimes := congrArg time hEvent
  change eventTime left right
    (labelShift offset (label (pointedEnumeration newLeft newRight i))) = _ at hTimes
  change time (pointedEnumeration newLeft newRight i) = _
  have hAt := (pointedEnumeration newLeft newRight i).property
  change time (pointedEnumeration newLeft newRight i) =
    eventTime newLeft newRight (label (pointedEnumeration newLeft newRight i)) at hAt
  rw [hAt, hTime, hTimes]
  rfl

@[simp] theorem pointedEnumeration_zero (left right : Stream) :
    pointedEnumeration left right 0 = ofLabel left right (false, 0) := by
  apply (labelEquiv left right).injective
  change pointedLabels left right 0 = (false, 0)
  apply (pointedLabels_eq_iff _ _ _ _).mpr
  simp [rank]

theorem mergeOffset_eq_rank (left right newLeft newRight : Stream) (h : ℝ)
    (offset : Bool → ℤ)
    (hTime : ∀ index, eventTime newLeft newRight index =
      eventTime left right (labelShift offset index) + h) :
    mergeOffset left right newLeft newRight h offset hTime =
      rank left right (false, offset false) := by
  unfold mergeOffset
  simp only [OrderIso.trans_apply, pointedEnumeration_zero]
  rw [rank_eq]
  change (pointedEnumeration left right).symm
    (ofLabel left right (false, 0 + offset false)) = _
  simp [pointedEnumeration, OrderIso.addRight, sub_eq_add_neg]

theorem measurable_rank_variable (left right : Ω → Stream)
    (hLeft : ∀ i, Measurable (fun ω => (left ω).time i))
    (hRight : ∀ i, Measurable (fun ω => (right ω).time i))
    (index : Ω → Bool × ℤ) (hIndex : Measurable index) :
    Measurable (fun ω => rank (left ω) (right ω) (index ω)) := by
  have hEval : Measurable (fun pair : (Bool × ℤ) × Ω =>
      rank (left pair.2) (right pair.2) pair.1) := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_rank left right hLeft hRight j
  have hPair : Measurable (fun ω : Ω => (index ω, ω)) := hIndex.prodMk measurable_id
  have h := hEval.comp hPair
  have hFunction : ((fun pair : (Bool × ℤ) × Ω =>
      rank (left pair.2) (right pair.2) pair.1) ∘ (fun ω : Ω => (index ω, ω))) =
      (fun ω => rank (left ω) (right ω) (index ω)) := by
    funext ω
    rfl
  rw [hFunction] at h
  exact h

end ButterflyQueues.TwoSidedMerge
