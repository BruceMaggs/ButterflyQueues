module
public import ButterflyQueues.PoissonSourceDecoder
public import ButterflyQueues.SelectionRelabel
public import ButterflyQueues.StationaryWorkloadLaw
public import ButterflyQueues.RatedButterfly
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PoissonClockFlow
open BilateralRenewal
abbrev Raw := Gaps × ℝ

def Good (pair : Raw) : Prop := PoissonSourceDecoder.Good pair ∧
  Tendsto (fun n : ℕ => anchor pair.1 (n : ℤ)) atTop atTop ∧
  Tendsto (fun n : ℕ => anchor pair.1 (-(n : ℤ))) atTop atBot

theorem measurableSet_good : MeasurableSet {pair | Good pair} := by
  have hf : MeasurableSet {pair : Raw | Tendsto (fun n : ℕ => anchor pair.1 (n : ℤ)) atTop atTop} :=
    measurableSet_tendsto _ (fun n => (measurable_anchor (n : ℤ)).comp measurable_fst)
  have hp : MeasurableSet {pair : Raw | Tendsto (fun n : ℕ => anchor pair.1 (-(n : ℤ))) atTop atBot} :=
    measurableSet_tendsto _ (fun n => (measurable_anchor (-(n : ℤ))).comp measurable_fst)
  exact PoissonSourceDecoder.measurableSet_good.inter (hf.inter hp)

theorem ae_good {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, Good pair := by
  have hBase := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.clock_ae_regular hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hBase
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ENNReal)
  filter_upwards [PoissonSourceDecoder.ae_good hr, hScaled] with pair hg hc
  exact ⟨hg, hc.2⟩

def stream (pair : Raw) (hg : Good pair) : TwoSidedMerge.Stream := by
  have hPast : ∀ t : ℝ, ∃ i : ℤ, anchor pair.1 i - pair.2 < t := by
    intro t
    obtain ⟨n, hn⟩ := ((tendsto_atBot.mp hg.2.2) (t + pair.2 - 1)).exists
    exact ⟨-(n : ℤ), by linarith⟩
  have hFuture : ∀ t : ℝ, ∃ i : ℤ, t < anchor pair.1 i - pair.2 := by
    intro t
    obtain ⟨n, hn⟩ := ((tendsto_atTop.mp hg.2.1) (t + pair.2 + 1)).exists
    exact ⟨(n : ℤ), by linarith⟩
  have hm : Monotone (fun i => anchor pair.1 i - pair.2) :=
    fun _ _ hij => sub_le_sub_right (anchor_monotone pair.1 hij) pair.2
  refine ⟨_, hm, ?_, hPast, hFuture⟩
  intro lo hi
  obtain ⟨a, ha⟩ := hPast lo
  obtain ⟨b, hb⟩ := hFuture hi
  apply (Set.finite_Icc a b).subset
  intro i hI
  constructor
  · by_contra h
    have hh := hm (show i ≤ a by omega)
    linarith [hI.1]
  · by_contra h
    have hh := hm (show b ≤ i by omega)
    linarith [hI.2]

def reversed (a : TwoSidedMerge.Stream) : TwoSidedMerge.Stream where
  time i := -a.time (-i)
  ordered := by intro i j hij; exact neg_le_neg (a.ordered (neg_le_neg hij))
  locallyFinite lo hi := by
    have hh := (a.locallyFinite (-hi) (-lo)).preimage
      (neg_injective : Function.Injective (fun i : ℤ => -i)).injOn
    apply hh.subset
    intro i hi'
    change -hi ≤ a.time (-i) ∧ a.time (-i) ≤ -lo
    constructor <;> linarith [hi'.1, hi'.2]
  past t := by
    obtain ⟨i, hi⟩ := a.future (-t)
    exact ⟨-i, by simpa only [neg_neg] using neg_lt_neg hi⟩
  future t := by
    obtain ⟨i, hi⟩ := a.past (-t)
    exact ⟨-i, by simpa only [neg_neg] using neg_lt_neg hi⟩

def offset (h : ℝ) (pair : Raw) : ℤ :=
  -TailCoupling.timeCut (fun i => -(anchor pair.1 (-i) - pair.2)) h

theorem measurable_offset (h : ℝ) : Measurable (offset h) :=
  (TailCoupling.measurable_timeCut _ (fun i =>
    (((measurable_anchor (-i)).comp measurable_fst).sub measurable_snd).neg) h).neg

def rawShift (h : ℝ) (pair : Raw) : Raw :=
  (fun i => pair.1 (i + offset h pair), pair.2 - anchor pair.1 (offset h pair) - h)

theorem measurable_rawShift (h : ℝ) : Measurable (rawShift h) := by
  have hGap (i : ℤ) : Measurable (fun pair : Raw => pair.1 (i + offset h pair)) :=
    BilateralSelection.measurable_integer_eval (fun pair : Raw => pair.1)
      (fun j => (measurable_pi_apply j).comp measurable_fst) _ (measurable_const.add (measurable_offset h))
  have hAnchor : Measurable (fun pair : Raw => anchor pair.1 (offset h pair)) :=
    BilateralSelection.measurable_integer_eval (fun pair : Raw => anchor pair.1)
      (fun j => (measurable_anchor j).comp measurable_fst) _ (measurable_offset h)
  exact (measurable_pi_iff.mpr hGap).prodMk ((measurable_snd.sub hAnchor).sub_const h)

theorem epochs_shift (h : ℝ) (pair : Raw) (i : ℤ) :
    anchor (rawShift h pair).1 i - (rawShift h pair).2 = anchor pair.1 (i + offset h pair) - pair.2 + h := by
  dsimp only [rawShift]
  rw [anchor_relabel]
  ring

theorem state_shift (h : ℝ) (pair : Raw) : state (rawShift h pair) =
    (state pair).map (fun t => t + h) := by
  have hm : Measurable (fun t : ℝ => t + h) := measurable_id.add_const h
  rw [state, state, Measure.map_sum hm.aemeasurable]
  simp only [Measure.map_dirac' hm, epochs_shift]
  exact Measure.sum_comp_equiv (StationaryButterflyStep.relabel (offset h pair))
    (fun i => Measure.dirac (anchor pair.1 i - pair.2 + h))

theorem rawShift_good (h : ℝ) (pair : Raw) (hg : Good pair) : Good (rawShift h pair) := by
  let a := stream pair hg
  let r := reversed a
  let c := TailCoupling.timeCut r.time h
  have h0 := (TailCoupling.timeCut_spec r h c).mpr le_rfl
  have h1 : r.time (c - 1) ≤ h := by
    apply le_of_not_gt
    intro hh
    have := (TailCoupling.timeCut_spec r h (c - 1)).mp hh
    omega
  have hPhase : 0 < (rawShift h pair).2 ∧ (rawShift h pair).2 ≤ roof (rawShift h pair).1 := by
    have he : offset h pair = -c := rfl
    dsimp only [rawShift]
    rw [he]
    change 0 < pair.2 - anchor pair.1 (-c) - h ∧
      pair.2 - anchor pair.1 (-c) - h ≤ (pair.1 (0 + -c) : ℝ)
    have hh0 : h < -(anchor pair.1 (-c) - pair.2) := h0
    have hh1 : -(anchor pair.1 (-(c - 1)) - pair.2) ≤ h := h1
    rw [show -(c - 1) = -c + 1 by omega, anchor_succ] at hh1
    simp only [zero_add]
    constructor <;> linarith
  have hF : Tendsto (fun n : ℕ => anchor (rawShift h pair).1 (n : ℤ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨i, hi⟩ := a.future (b - (rawShift h pair).2 - h)
    filter_upwards [eventually_ge_atTop ((i - offset h pair).toNat)] with n hn
    have hle : i ≤ (n : ℤ) + offset h pair := by omega
    have he := epochs_shift h pair (n : ℤ)
    have hh := a.ordered hle
    change b - (rawShift h pair).2 - h < anchor pair.1 i - pair.2 at hi
    change anchor pair.1 i - pair.2 ≤ anchor pair.1 ((n : ℤ) + offset h pair) - pair.2 at hh
    linarith
  have hP : Tendsto (fun n : ℕ => anchor (rawShift h pair).1 (-(n : ℤ))) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    obtain ⟨i, hi⟩ := a.past (b - (rawShift h pair).2 - h)
    filter_upwards [eventually_ge_atTop ((offset h pair - i).toNat)] with n hn
    have hle : -(n : ℤ) + offset h pair ≤ i := by omega
    have he := epochs_shift h pair (-(n : ℤ))
    have hh := a.ordered hle
    change anchor pair.1 i - pair.2 < b - (rawShift h pair).2 - h at hi
    change anchor pair.1 (-(n : ℤ) + offset h pair) - pair.2 ≤ anchor pair.1 i - pair.2 at hh
    linarith
  exact ⟨⟨fun i => hg.1.1 _, hPhase,
    fun n => BilateralRenewal.state_Icc_ne_top _ hF hP _ _ _⟩, hF, hP⟩

theorem decode_shift (h : ℝ) (pair : Raw) (hg : Good pair) :
    PoissonSourceDecoder.decode ((state pair).map (fun t => t + h)) = rawShift h pair := by
  rw [← state_shift]
  exact PoissonSourceDecoder.decode_state _ (rawShift_good h pair hg).1

theorem rawShift_preserving {rate : NNReal} (hr : 0 < rate) (h : ℝ) :
    MeasurePreserving (rawShift h) (PoissonOriginCalibration.samplingLaw rate)
      (PoissonOriginCalibration.samplingLaw rate) := by
  have hState : MeasurePreserving state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  have hTranslate : MeasurePreserving (fun points : Measure ℝ => points.map (fun t => t + h))
      (EquilibriumExponential.sourceLaw rate) (EquilibriumExponential.sourceLaw rate) := by
    refine ⟨Measure.measurable_map _ (measurable_id.add_const h), ?_⟩
    have he : BilateralRenewal.moveOrigin (-h) =
        (fun points : Measure ℝ => points.map (fun t => t + h)) := by
      funext points
      change points.map (fun t => t - -h) = points.map (fun t => t + h)
      congr 1
      funext t
      exact sub_neg_eq_add t h
    rw [← he]
    exact EquilibriumExponential.sourceLaw_stationary rate (-h)
  have hp := (PoissonSourceDecoder.decode_preserving hr).comp (hTranslate.comp hState)
  refine ⟨measurable_rawShift h, ?_⟩
  calc
    _ = (PoissonOriginCalibration.samplingLaw rate).map
        (PoissonSourceDecoder.decode ∘ (fun points : Measure ℝ => points.map (fun t => t + h)) ∘ state) := by
      apply Measure.map_congr
      filter_upwards [ae_good hr] with pair hg
      exact (decode_shift h pair hg).symm
    _ = _ := hp.map_eq

end ButterflyQueues.PoissonClockFlow
