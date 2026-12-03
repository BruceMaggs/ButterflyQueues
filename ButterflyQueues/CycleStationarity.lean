module
public import ButterflyQueues.StationaryDisplacement

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Real-time stationarity from a stationary sequence of cycles

The occupation law integrates over an entire cycle, rather than sampling a
uniform fraction of a typical cycle. The latter would omit the length bias.
This construction is used to turn arrival-indexed renewal inputs into a
real-time stationary point process.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace ButterflyQueues.CycleStationarity

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def strip (lower upper : Ω → ℝ) : Set (Ω × ℝ) :=
  {pair | lower pair.1 < pair.2 ∧ pair.2 ≤ upper pair.1}

theorem measurableSet_strip {lower upper : Ω → ℝ}
    (hLower : Measurable lower) (hUpper : Measurable upper) :
    MeasurableSet (strip lower upper) :=
  (measurableSet_lt (hLower.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hUpper.comp measurable_fst))

noncomputable def window (μ : Measure Ω) (state : Ω × ℝ → E)
    (lower upper : Ω → ℝ) : Measure E :=
  ((μ.prod volume).restrict (strip lower upper)).map state

omit [MeasurableSpace Ω] in
theorem strip_disjoint (lower middle upper : Ω → ℝ) :
    Disjoint (strip lower middle) (strip middle upper) := by
  apply Set.disjoint_left.mpr
  intro pair hLeft hRight
  exact not_lt_of_ge hLeft.2 hRight.1

omit [MeasurableSpace Ω] in
theorem strip_union (lower middle upper : Ω → ℝ)
    (hLM : ∀ ω, lower ω ≤ middle ω) (hMU : ∀ ω, middle ω ≤ upper ω) :
    strip lower middle ∪ strip middle upper = strip lower upper := by
  ext pair
  change ((lower pair.1 < pair.2 ∧ pair.2 ≤ middle pair.1) ∨
    (middle pair.1 < pair.2 ∧ pair.2 ≤ upper pair.1)) ↔
      (lower pair.1 < pair.2 ∧ pair.2 ≤ upper pair.1)
  constructor
  · rintro (h | h)
    · exact ⟨h.1, h.2.trans (hMU _)⟩
    · exact ⟨(hLM _).trans_lt h.1, h.2⟩
  · rintro ⟨hLower, hUpper⟩
    by_cases hMiddle : pair.2 ≤ middle pair.1
    · exact Or.inl ⟨hLower, hMiddle⟩
    · exact Or.inr ⟨lt_of_not_ge hMiddle, hUpper⟩

theorem window_add_adjacent (μ : Measure Ω) (state : Ω × ℝ → E)
    (hState : Measurable state) (lower middle upper : Ω → ℝ)
    (hMiddle : Measurable middle) (hUpper : Measurable upper)
    (hLM : ∀ ω, lower ω ≤ middle ω) (hMU : ∀ ω, middle ω ≤ upper ω) :
    window μ state lower middle + window μ state middle upper = window μ state lower upper := by
  unfold window
  rw [← Measure.map_add _ _ hState,
    ← Measure.restrict_union (strip_disjoint lower middle upper)
      (measurableSet_strip hMiddle hUpper), strip_union lower middle upper hLM hMU]

/-- Change phase by an input-dependent amount. Lebesgue phase measure is
preserved separately in every fiber. -/
theorem window_rephase (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E)
    (hState : Measurable state) (lower upper offset : Ω → ℝ)
    (hLower : Measurable lower) (hUpper : Measurable upper) (hOffset : Measurable offset) :
    window μ (fun pair => state (pair.1, pair.2 + offset pair.1)) lower upper =
      window μ state (fun ω => lower ω + offset ω) (fun ω => upper ω + offset ω) := by
  have hShift : MeasurePreserving
      (fun pair : Ω × ℝ => (pair.1, pair.2 + offset pair.1))
      (μ.prod volume) (μ.prod volume) := by
    simpa only [id_eq] using (MeasurePreserving.id μ).skew_product
      (μc := (volume : Measure ℝ)) (μd := volume)
      (g := fun ω t => t + offset ω) (by fun_prop)
      (Filter.Eventually.of_forall (fun ω => (measurePreserving_add_right volume (offset ω)).map_eq))
  have hSet : (fun pair : Ω × ℝ => (pair.1, pair.2 + offset pair.1)) ⁻¹'
      strip (fun ω => lower ω + offset ω) (fun ω => upper ω + offset ω) = strip lower upper := by
    ext pair
    simp only [strip, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hA, hB⟩ <;> constructor <;> linarith
  have hRestricted := hShift.restrict_preimage
    (measurableSet_strip (lower := fun ω => lower ω + offset ω)
      (upper := fun ω => upper ω + offset ω) (hLower.add hOffset) (hUpper.add hOffset))
  rw [hSet] at hRestricted
  have h := congrArg (fun measure : Measure (Ω × ℝ) => measure.map state) hRestricted.map_eq
  rw [Measure.map_map hState hShift.measurable] at h
  exact h

theorem window_base_preserving (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E)
    (hState : Measurable state) (baseShift : Ω → Ω)
    (hBase : MeasurePreserving baseShift μ μ) (a b : ℝ) :
    window μ (fun pair => state (baseShift pair.1, pair.2)) (fun _ => a) (fun _ => b) =
      window μ state (fun _ => a) (fun _ => b) := by
  have hShift := hBase.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hSet : Prod.map baseShift id ⁻¹' strip (fun _ : Ω => a) (fun _ => b) =
      strip (fun _ : Ω => a) (fun _ => b) := by ext pair; rfl
  have hRestricted := hShift.restrict_preimage
    (measurableSet_strip (lower := fun _ : Ω => a) (upper := fun _ => b)
      measurable_const measurable_const)
  rw [hSet] at hRestricted
  have h := congrArg (fun measure : Measure (Ω × ℝ) => measure.map state) hRestricted.map_eq
  rw [Measure.map_map hState hShift.measurable] at h
  exact h

theorem window_const (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E) (a b : ℝ) :
    window μ state (fun _ => a) (fun _ => b) =
      (μ.prod (volume.restrict (Set.Ioc a b))).map state := by
  have hSet : strip (fun _ : Ω => a) (fun _ => b) = Set.univ ×ˢ Set.Ioc a b := by
    ext pair
    simp [strip]
  unfold window
  rw [hSet, ← Measure.prod_restrict, Measure.restrict_univ]

theorem window_const_finite (μ : Measure Ω) [IsFiniteMeasure μ]
    (state : Ω × ℝ → E) (a b : ℝ) :
    IsFiniteMeasure (window μ state (fun _ => a) (fun _ => b)) := by
  rw [window_const]
  infer_instance

/-- Shifting a cycle occupation law by any nonnegative time preserves it.
The only stationarity premise concerns the cycle-indexed base input. -/
theorem window_stationary_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    (roof : Ω → ℝ) (hRoof : Measurable roof) (hNonneg : ∀ ω, 0 ≤ roof ω)
    (baseShift : Ω → Ω) (hBase : MeasurePreserving baseShift μ μ)
    (state : Ω × ℝ → E) (hState : Measurable state)
    (action : ℝ → E → E) (hAction : ∀ h, Measurable (action h))
    (hPhase : ∀ ω t h, state (ω, t + h) = action h (state (ω, t)))
    (hCycle : ∀ ω t, state (ω, t + roof ω) = state (baseShift ω, t))
    (h : ℝ) (hh : 0 ≤ h) :
    (window μ state (fun _ => 0) roof).map (action h) = window μ state (fun _ => 0) roof := by
  have hFirst : (window μ state (fun _ => 0) roof).map (action h) =
      window μ state (fun _ => h) (fun ω => roof ω + h) := by
    unfold window
    rw [Measure.map_map (hAction h) hState]
    have hFun : action h ∘ state = fun pair : Ω × ℝ => state (pair.1, pair.2 + h) := by
      funext pair
      exact (hPhase pair.1 pair.2 h).symm
    rw [hFun]
    change window μ (fun pair => state (pair.1, pair.2 + h)) (fun _ => 0) roof =
      window μ state (fun _ => h) (fun ω => roof ω + h)
    simpa only [zero_add] using window_rephase μ state hState (fun _ => 0) roof (fun _ => h)
      measurable_const hRoof measurable_const
  have hBoundary : window μ state roof (fun ω => roof ω + h) =
      window μ state (fun _ => 0) (fun _ => h) := by
    have hRephase := window_rephase μ state hState (fun _ => 0) (fun _ => h) roof
      measurable_const measurable_const hRoof
    have hFun : (fun pair : Ω × ℝ => state (pair.1, pair.2 + roof pair.1)) =
        fun pair => state (baseShift pair.1, pair.2) := by
      funext pair
      exact hCycle pair.1 pair.2
    rw [hFun] at hRephase
    simp only [zero_add, add_comm h] at hRephase
    rw [← hRephase, window_base_preserving μ state hState baseShift hBase]
  have hLeft := window_add_adjacent μ state hState (fun _ => 0) (fun _ => h)
    (fun ω => roof ω + h) measurable_const (hRoof.add measurable_const)
    (fun _ => hh) (fun ω => by have := hNonneg ω; linarith)
  have hRight := window_add_adjacent μ state hState (fun _ => 0) roof
    (fun ω => roof ω + h) hRoof (hRoof.add measurable_const) hNonneg (fun _ => by linarith)
  rw [hBoundary] at hRight
  have hBalance : window μ state (fun _ => 0) (fun _ => h) +
      window μ state (fun _ => h) (fun ω => roof ω + h) =
      window μ state (fun _ => 0) (fun _ => h) + window μ state (fun _ => 0) roof := by
    calc
      _ = window μ state (fun _ => 0) (fun ω => roof ω + h) := hLeft
      _ = _ := hRight.symm.trans (add_comm _ _)
  have := window_const_finite μ state 0 h
  rw [hFirst]
  ext events hEvents
  have h := congrArg (fun measure : Measure E => measure events) hBalance
  simp only [add_apply] at h
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp h

theorem window_stationary (μ : Measure Ω) [IsFiniteMeasure μ]
    (roof : Ω → ℝ) (hRoof : Measurable roof) (hNonneg : ∀ ω, 0 ≤ roof ω)
    (baseShift : Ω → Ω) (hBase : MeasurePreserving baseShift μ μ)
    (state : Ω × ℝ → E) (hState : Measurable state)
    (action : ℝ → E → E) (hAction : ∀ h, Measurable (action h))
    (hInverse : ∀ h x, action h (action (-h) x) = x)
    (hPhase : ∀ ω t h, state (ω, t + h) = action h (state (ω, t)))
    (hCycle : ∀ ω t, state (ω, t + roof ω) = state (baseShift ω, t)) (h : ℝ) :
    (window μ state (fun _ => 0) roof).map (action h) =
      window μ state (fun _ => 0) roof := by
  by_cases hh : 0 ≤ h
  · exact window_stationary_nonneg μ roof hRoof hNonneg baseShift hBase
      state hState action hAction hPhase hCycle h hh
  · have hNegative := window_stationary_nonneg μ roof hRoof hNonneg baseShift hBase
      state hState action hAction hPhase hCycle (-h) (by linarith)
    have hRestore := congrArg (fun measure : Measure E => measure.map (action h)) hNegative
    rw [Measure.map_map (hAction h) (hAction (-h))] at hRestore
    have hFunction : action h ∘ action (-h) = id := funext (hInverse h)
    rw [hFunction, Measure.map_id] at hRestore
    exact hRestore.symm

theorem window_mass (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E)
    (hState : Measurable state) (roof : Ω → ℝ) (hRoof : Measurable roof) :
    window μ state (fun _ => 0) roof Set.univ = ∫⁻ ω, ENNReal.ofReal (roof ω) ∂μ := by
  unfold window
  rw [Measure.map_apply hState MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.prod_apply (measurableSet_strip measurable_const hRoof)]
  apply lintegral_congr
  intro ω
  change volume (Set.Ioc 0 (roof ω)) = _
  rw [Real.volume_Ioc, sub_zero]

/-- Normalized cycle occupation; the multiplier is the renewal arrival rate. -/
noncomputable def law (μ : Measure Ω) (state : Ω × ℝ → E)
    (roof : Ω → ℝ) (rate : ℝ≥0) : Measure E :=
  (rate : ℝ≥0∞) • window μ state (fun _ => 0) roof

theorem law_probability (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E)
    (hState : Measurable state) (roof : Ω → ℝ) (hRoof : Measurable roof) (rate : ℝ≥0)
    (hMass : (rate : ℝ≥0∞) * (∫⁻ ω, ENNReal.ofReal (roof ω) ∂μ) = 1) :
    IsProbabilityMeasure (law μ state roof rate) := by
  constructor
  rw [law, smul_apply, smul_eq_mul, window_mass μ state hState roof hRoof]
  exact hMass

theorem law_stationary (μ : Measure Ω) [IsFiniteMeasure μ]
    (roof : Ω → ℝ) (hRoof : Measurable roof) (hNonneg : ∀ ω, 0 ≤ roof ω)
    (baseShift : Ω → Ω) (hBase : MeasurePreserving baseShift μ μ)
    (state : Ω × ℝ → E) (hState : Measurable state)
    (action : ℝ → E → E) (hAction : ∀ h, Measurable (action h))
    (hInverse : ∀ h x, action h (action (-h) x) = x)
    (hPhase : ∀ ω t h, state (ω, t + h) = action h (state (ω, t)))
    (hCycle : ∀ ω t, state (ω, t + roof ω) = state (baseShift ω, t))
    (rate : ℝ≥0) (h : ℝ) : (law μ state roof rate).map (action h) =
      law μ state roof rate := by
  rw [law, Measure.map_smul _ (hAction h).aemeasurable,
    window_stationary μ roof hRoof hNonneg baseShift hBase state hState
      action hAction hInverse hPhase hCycle h]

end ButterflyQueues.CycleStationarity
