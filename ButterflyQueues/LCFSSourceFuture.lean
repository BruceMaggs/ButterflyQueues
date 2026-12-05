module
public import ButterflyQueues.LCFSCycleFuture

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSSourceFuture
open BilateralRenewal LCFSSourceRegeneration PacketFuture LCFSSourceRootSampling

theorem rootRaw_eq (gaps : Gaps) :
    LCFSBusyRegeneration.unitFromTail (futureGaps gaps) =
      LCFSTermination.sourceSample (shifted gaps 1) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext n
      change (gaps (((n + 1 : ℕ) : ℤ) + 1) : ℝ) = (gaps (((n : ℤ) + 1) + 1) : ℝ)
      congr 2
  · rfl

theorem cut_records_next_arrival (gaps : Gaps) (hGap : 0 < (gaps 0 : ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    cut (LCFSSourcePaths.records (gaps, roof gaps + t)) =
    cut (LCFSCycles.moveOrigin t (Measure.sum (fun n : ℕ => Measure.dirac
      (anchor (shifted gaps 1) (n : ℤ),
        LCFSSourcePaths.departure (anchor (shifted gaps 1)) (n : ℤ))))) := by
  classical
  unfold LCFSSourcePaths.records cut
  rw [Measure.restrict_sum _ measurableSet_futureSet]
  rw [sum_int_of_nonpositive_zero _ (fun i hi => ?_)]
  · unfold LCFSCycles.moveOrigin
    rw [Measure.map_sum (LCFSCycles.measurable_moveEvent t).aemeasurable]
    simp_rw [Measure.map_dirac' (LCFSCycles.measurable_moveEvent t)]
    rw [Measure.restrict_sum _ measurableSet_futureSet]
    apply congrArg Measure.sum
    funext n
    have hAnchor1 : anchor gaps 1 = roof gaps := by
      simpa only [zero_add, anchor_zero, roof] using anchor_succ gaps 0
    have hBirth := anchor_relabel gaps 1 (n : ℤ)
    have hDeath := departure_shifted gaps 1 (n : ℤ)
    change (Measure.dirac (anchor gaps ((n : ℤ) + 1) - (roof gaps + t),
      LCFSSourcePaths.departure (anchor gaps) ((n : ℤ) + 1) - (roof gaps + t))).restrict futureSet =
        (Measure.dirac (anchor (shifted gaps 1) (n : ℤ) - t,
          LCFSSourcePaths.departure (anchor (shifted gaps 1)) (n : ℤ) - t)).restrict futureSet
    rw [hDeath]
    change (Measure.dirac _).restrict futureSet = (Measure.dirac
      (anchor (fun j => gaps (j + 1)) (n : ℤ) - t, _)).restrict futureSet
    rw [hBirth, hAnchor1]
    congr 2 <;> ext <;> ring
  · have hBefore : anchor gaps i - (roof gaps + t) < 0 := by
      have hm := anchor_monotone gaps hi
      rw [anchor_zero] at hm
      change 0 < roof gaps at hGap
      linarith
    rw [restrict_dirac' measurableSet_futureSet]
    have hNot : (anchor gaps i - (roof gaps + t),
      LCFSSourcePaths.departure (anchor gaps) i - (roof gaps + t)) ∉ futureSet := not_le.mpr hBefore
    simp only [hNot, ↓reduceIte]

def rootTime (pair : Gaps × ℝ) : ℝ := roof pair.1 - pair.2

theorem measurable_rootTime : Measurable rootTime :=
  (measurable_roof.comp measurable_fst).sub measurable_snd

def observedFuture (pair : (Gaps × ℝ) × ℝ) : Measure (ℝ × ℝ) :=
  cut (LCFSSourcePaths.records (pair.1.1, pair.1.2 + pair.2))

theorem measurable_observedFuture : Measurable observedFuture :=
  measurable_cut.comp (LCFSSourcePaths.measurable_records.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)))

theorem ae_root_future_match {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ t, 0 ≤ t →
      observedFuture (pair, t + rootTime pair) = view (nextRootCycles pair, t) := by
  have hFuture := (shifted_preserving hr 1).quasiMeasurePreserving.ae
    (ae_extracted_future_packets hr hRate)
  have hBase := hFuture.and (EquilibriumExponential.gaps_ae_positive hr)
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae hBase
  have hSample := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  filter_upwards [hSample] with pair hp
  intro t ht
  unfold observedFuture rootTime
  have hTime : pair.2 + (t + (roof pair.1 - pair.2)) = roof pair.1 + t := by ring
  rw [hTime, cut_records_next_arrival pair.1 (hp.2 0) t ht, view_eq_moveOrigin]
  unfold nextRootCycles
  rw [rootRaw_eq]
  have hPackets := hp.1
  change futurePackets (LCFSInfiniteRegeneration.cycles
    (LCFSTermination.sourceSample (shifted pair.1 1))) = _ at hPackets
  rw [hPackets]

end ButterflyQueues.LCFSSourceFuture
