module
public import ButterflyQueues.LCFSFutureInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.ExponentialIndependentIncrements
open BilateralRenewal ExponentialStationaryGenerator LCFSFutureInput

def reverseArray (array : Gaps) : Gaps := fun i => array (1 - i)

theorem sample_reverse (array : Gaps) :
    sample (reverseArray array) =
      (ExponentialSourceReversal.reverseGaps (sample array).1,
        roof (sample array).1 - (sample array).2) := by
  apply Prod.ext
  · funext i
    by_cases hi : i = 0
    · subst i
      simp only [ExponentialSourceReversal.reverseGaps, neg_zero, sample_gap_zero, reverseArray,
        sub_zero, sub_self]
      exact add_comm _ _
    · rw [sample_gap_nonzero _ _ hi]
      change array (1 - (if i < 0 then i else i + 1)) = (sample array).1 (-i)
      rw [sample_gap_nonzero _ _ (by omega)]
      congr 1
      split_ifs <;> omega
  · rw [sample_phase, sample_phase]
    change (array (1 - 0) : ℝ) = ((sample array).1 0 : ℝ) - (array 0 : ℝ)
    rw [sample_gap_zero, NNReal.coe_add]
    simp only [sub_zero]
    ring

theorem state_sample_reverse (array : Gaps) :
    BilateralRenewal.state (sample (reverseArray array)) =
      PoissonDeparture.reflect (BilateralRenewal.state (sample array)) := by
  rw [sample_reverse]
  exact ExponentialSourceReversal.state_reverse _

def reversedFuture (input : Past) : Future := fun i => input ⟨1 - i.val, by have := i.property; omega⟩

def pastProcess (input : Past) : Measure ℝ := PoissonDeparture.reflect (futureProcess (reversedFuture input))

theorem measurable_reversedFuture : Measurable reversedFuture :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply _)

theorem measurable_pastProcess : Measurable pastProcess :=
  PoissonDeparture.measurable_reflect.comp (measurable_futureProcess.comp measurable_reversedFuture)

/-- Reflecting the verified future construction identifies the complete
past source from past innovations and the origin age. -/
theorem past_sample_eq (array : Gaps) (hAge : 0 < array 0) :
    PoissonDeparture.past (BilateralRenewal.state (sample array)) = pastProcess (past array) := by
  have hFuture := future_sample_eq (reverseArray array)
    (show 0 < reverseArray array 1 from hAge)
  rw [state_sample_reverse] at hFuture
  have hPast := PoissonDeparture.past_reflect
    (PoissonDeparture.reflect (BilateralRenewal.state (sample array)))
  rw [PoissonDeparture.reflect_reflect] at hPast
  rw [hPast, hFuture]
  rfl

/-- Independence of complete past and future source point measures on the
iid generator, including all point locations, not just interval counts. -/
theorem generator_past_future_independent {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun (fun array => PoissonDeparture.past (BilateralRenewal.state (sample array)))
      (fun array => PoissonDeparture.future (BilateralRenewal.state (sample array)))
      (EquilibriumExponential.gapProcessLaw rate) := by
  have hi := (past_future_independent hr).comp measurable_pastProcess measurable_futureProcess
  apply hi.congr
  · filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
    exact (past_sample_eq array (by exact_mod_cast hp 0)).symm
  · filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
    exact (future_sample_eq array (by exact_mod_cast hp 1)).symm

/-- The actual stationary exponential source has independent past and
future point measures. No Poisson count-law hypothesis is assumed. -/
theorem source_past_future_independent {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun PoissonDeparture.past PoissonDeparture.future (EquilibriumExponential.sourceLaw rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  have := EquilibriumExponential.sourceLaw_probability rate
  have hSource : MeasurePreserving (BilateralRenewal.state ∘ sample)
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.sourceLaw rate) :=
    (show MeasurePreserving BilateralRenewal.state (PoissonOriginCalibration.samplingLaw rate)
        (EquilibriumExponential.sourceLaw rate) from
      ⟨BilateralRenewal.measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩).comp
        (sample_preserving hr)
  have hPair : Measurable (fun events : Measure ℝ =>
      (PoissonDeparture.past events, PoissonDeparture.future events)) :=
    PoissonDeparture.measurable_past.prodMk PoissonDeparture.measurable_future
  have hIdent : IdentDistrib
      (fun array => (PoissonDeparture.past (BilateralRenewal.state (sample array)),
        PoissonDeparture.future (BilateralRenewal.state (sample array))))
      (fun events : Measure ℝ => (PoissonDeparture.past events, PoissonDeparture.future events))
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.sourceLaw rate) := by
    refine ⟨(hPair.comp hSource.measurable).aemeasurable, hPair.aemeasurable, ?_⟩
    change (EquilibriumExponential.gapProcessLaw rate).map
      ((fun events : Measure ℝ => (PoissonDeparture.past events, PoissonDeparture.future events)) ∘
        (BilateralRenewal.state ∘ sample)) = _
    rw [← Measure.map_map hPair hSource.measurable, hSource.map_eq]
  exact indepFun_of_identDistrib_pair (generator_past_future_independent hr) hIdent

/-- Complete past/future independence holds at every deterministic time
cut, by the already proved real-time stationarity of the actual source. -/
theorem source_cut_independent {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    IndepFun (PoissonDeparture.past ∘ BilateralRenewal.moveOrigin t)
      (PoissonDeparture.future ∘ BilateralRenewal.moveOrigin t)
      (EquilibriumExponential.sourceLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  exact PoissonDeparture.indep_precomp_preserving PoissonDeparture.measurable_past
    PoissonDeparture.measurable_future (source_past_future_independent hr)
    (BilateralRenewal.moveOrigin t) (EquilibriumExponential.moveOrigin_preserving rate t)

def before (t : ℝ) (events : Measure ℝ) : Measure ℝ := events.restrict (Set.Iio t)
def after (t : ℝ) (events : Measure ℝ) : Measure ℝ := events.restrict (Set.Ioi t)

theorem uncenter_past (t : ℝ) (events : Measure ℝ) :
    (PoissonDeparture.past (BilateralRenewal.moveOrigin t events)).map (fun x => x + t) = before t events := by
  have hSub : Measurable (fun x : ℝ => x - t) := measurable_id.sub_const t
  have hAdd : Measurable (fun x : ℝ => x + t) := measurable_id.add_const t
  unfold PoissonDeparture.past BilateralRenewal.moveOrigin before
  rw [Measure.restrict_map hSub measurableSet_Iio,
    Measure.map_map hAdd hSub]
  have hId : (fun x : ℝ => x + t) ∘ (fun x => x - t) = id := by funext x; simp
  have hSet : (fun x : ℝ => x - t) ⁻¹' Set.Iio 0 = Set.Iio t := by ext x; simp
  rw [hId, Measure.map_id, hSet]

theorem uncenter_future (t : ℝ) (events : Measure ℝ) :
    (PoissonDeparture.future (BilateralRenewal.moveOrigin t events)).map (fun x => x + t) = after t events := by
  have hSub : Measurable (fun x : ℝ => x - t) := measurable_id.sub_const t
  have hAdd : Measurable (fun x : ℝ => x + t) := measurable_id.add_const t
  unfold PoissonDeparture.future BilateralRenewal.moveOrigin after
  rw [Measure.restrict_map hSub measurableSet_Ioi,
    Measure.map_map hAdd hSub]
  have hId : (fun x : ℝ => x + t) ∘ (fun x => x - t) = id := by funext x; simp
  have hSet : (fun x : ℝ => x - t) ⁻¹' Set.Ioi 0 = Set.Ioi t := by ext x; simp
  rw [hId, Measure.map_id, hSet]

/-- Independent source restrictions on both sides of any deterministic cut,
expressed in the original calendar coordinates. -/
theorem source_restrictions_independent {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    IndepFun (before t) (after t) (EquilibriumExponential.sourceLaw rate) := by
  have h := (source_cut_independent hr t).comp
    (Measure.measurable_map (fun x : ℝ => x + t) (measurable_id.add_const t))
    (Measure.measurable_map (fun x : ℝ => x + t) (measurable_id.add_const t))
  convert h using 1 <;> funext events
  · exact (uncenter_past t events).symm
  · exact (uncenter_future t events).symm

/-- Counts of arbitrary measurable sets separated by a deterministic cut
are independent; their sets need not be intervals. -/
theorem separated_counts_independent {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ)
    (s u : Set ℝ) (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hBefore : s ⊆ Set.Iio t) (hAfter : u ⊆ Set.Ioi t) :
    IndepFun (fun events : Measure ℝ => events s) (fun events => events u)
      (EquilibriumExponential.sourceLaw rate) := by
  have h := (source_restrictions_independent hr t).comp
    (Measure.measurable_coe hs) (Measure.measurable_coe hu)
  have hS : (fun events : Measure ℝ => (before t events) s) = fun events => events s := by
    funext events
    rw [before, Measure.restrict_apply hs, Set.inter_eq_left.mpr hBefore]
  have hU : (fun events : Measure ℝ => (after t events) u) = fun events => events u := by
    funext events
    rw [after, Measure.restrict_apply hu, Set.inter_eq_left.mpr hAfter]
  exact hS ▸ hU ▸ h

theorem generator_no_origin_atom (array : Gaps) (hAge : 0 < array 0) (hResidual : 0 < array 1) :
    BilateralRenewal.state (sample array) {0} = 0 := by
  rw [BilateralRenewal.state, Measure.sum_apply _ (measurableSet_singleton 0)]
  apply tsum_eq_zero_iff.mpr
  intro i
  have hNe : anchor (sample array).1 i - (sample array).2 ≠ 0 := by
    by_cases hi : i ≤ 0
    · have hm := anchor_monotone (sample array).1 hi
      rw [anchor_zero] at hm
      rw [sample_phase]
      have ha : (0 : ℝ) < array 0 := hAge
      linarith
    · let n := (i - 1).toNat
      have hiN : i = (n : ℤ) + 1 := by dsimp [n]; omega
      rw [hiN, anchor_sample_future]
      exact ne_of_gt (futureTime_pos _ hResidual n)
  simp [Measure.dirac_apply', measurableSet_singleton, hNe]

/-- A deterministic observation time is almost surely not a source point. -/
theorem source_no_atom_zero {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, events {0} = 0 := by
  have hSource : MeasurePreserving (BilateralRenewal.state ∘ sample)
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.sourceLaw rate) :=
    (show MeasurePreserving BilateralRenewal.state (PoissonOriginCalibration.samplingLaw rate)
        (EquilibriumExponential.sourceLaw rate) from
      ⟨BilateralRenewal.measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩).comp
        (sample_preserving hr)
  rw [← hSource.map_eq]
  apply (ae_map_iff hSource.measurable.aemeasurable
    (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton 0)) measurable_const)).2
  filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
  exact generator_no_origin_atom array (by exact_mod_cast hp 0) (by exact_mod_cast hp 1)

theorem source_no_atom {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, events {t} = 0 := by
  have h := (EquilibriumExponential.moveOrigin_preserving rate t).quasiMeasurePreserving.ae
    (source_no_atom_zero hr)
  filter_upwards [h] with events he
  have hSet : (fun x : ℝ => x - t) ⁻¹' ({0} : Set ℝ) = {t} := by ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact sub_eq_zero
  have hSub : Measurable (fun x : ℝ => x - t) := measurable_id.sub_const t
  change (events.map (fun x : ℝ => x - t)) {0} = 0 at he
  rw [Measure.map_apply hSub (measurableSet_singleton 0), hSet] at he
  exact he
end ButterflyQueues.ExponentialIndependentIncrements
