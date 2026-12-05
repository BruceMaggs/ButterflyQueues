module
public import ButterflyQueues.LCFSParserLayout

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParsedPacketAgreement
open LCFSEventIteration LCFSParserLayout

structure Matches (history : Queue.History) : Prop where
  clockService : LCFSTreeClock.Matches history
  paired : Paired (LCFSTreeClock.ofHistory history) (LCFSPacketParser.ofHistory history)

theorem matches_initial : Matches Queue.initial := by
  constructor
  · exact LCFSTreeClock.matches_initial
  · constructor
    · change Layout 0 [LCFSTreeParser.fresh 0] [(0, 0)]
      simp [Layout, Boundary, LCFSTreeParser.fresh, LCFSChildPlacement.work_nil]
    · change FiniteCounting.counting ([] : List (ℝ × ℝ)) =
        forest [LCFSTreeParser.fresh 0] [(0, 0)] + rootsMeasure []
      simp [forest, rootsMeasure, LCFSTreeParser.fresh, LCFSChildPlacement.descendants_nil,
        LCFSChildRelabel.counting_nil]

theorem matches_next (sample : LCFSTermination.Raw) (h : Matches sample.1.1)
    (hg : 0 < sample.2) : Matches (LCFSTermination.next sample).1.1 := by
  classical
  by_cases hd : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, hd, ↓reduceIte] using h
  have hRes : sample.1.1.1 ≠ [] := by
    intro he
    exact hd (by change sample.1.1.1.length = 0; rw [he]; rfl)
  obtain ⟨residual, residuals, hStack⟩ := List.exists_cons_of_ne_nil hRes
  have hFrames : (LCFSTreeClock.ofHistory sample.1.1).2.1 ≠ [] := by
    intro he
    have hLen := LCFSTreeClock.service_length _ _ h.clockService.service
    rw [he, hStack] at hLen
    simp at hLen
  obtain ⟨frame, frames, hFrame⟩ := List.exists_cons_of_ne_nil hFrames
  have hPending : (LCFSPacketParser.ofHistory sample.1.1).2.1 ≠ [] := by
    intro he
    have hp := h.paired.layout
    rw [hFrame, he] at hp
    exact hp
  obtain ⟨packet, pending, hPacket⟩ := List.exists_cons_of_ne_nil hPending
  have hTree : LCFSTreeClock.ofHistory sample.1.1 =
      (sample.1.1.2.1, frame :: frames, (LCFSTreeClock.ofHistory sample.1.1).2.2) :=
    Prod.ext h.clockService.clock (Prod.ext hFrame rfl)
  have hPackets : LCFSPacketParser.ofHistory sample.1.1 =
      ((LCFSPacketParser.ofHistory sample.1.1).1, packet :: pending,
        (LCFSPacketParser.ofHistory sample.1.1).2.2) := Prod.ext rfl (Prod.ext hPacket rfl)
  have hPair := h.paired
  rw [hTree, hPackets] at hPair
  have hService := h.clockService.service
  rw [hFrame, hStack] at hService
  have hThreshold : Queue.threshold sample.1.1 = (residual : ℝ) := by
    change LCFSClockRestart.serviceThreshold sample.1.1.1 = _
    rw [hStack]
    rfl
  constructor
  · exact LCFSTreeClock.matches_next sample h.clockService hg.le
  · by_cases ha : sample.2 < Queue.threshold sample.1.1
    · rw [LCFSTreeClock.next_arrival sample hd ha, LCFSPacketParser.next_arrival sample hd ha,
        hTree, hPackets]
      have hBefore : sample.2 < (residual : ℝ) := by rwa [hThreshold] at ha
      have hMark := (LCFSTreeClock.interruption_mark_exact frame residual sample.2
        hService.1.1 hService.1.2 hg.le hBefore).1
      exact paired_arrival _ _ _ _ _ _ _ _ hPair sample.2 hg hMark
    · rw [LCFSTreeClock.next_completion sample hd ha, LCFSPacketParser.next_completion sample hd ha,
        hTree, hPackets, hThreshold]
      cases frames with
      | nil =>
        cases pending with
        | nil => exact paired_completion_root _ _ _ _ _ _ hPair residual hService.1.1
        | cons p ps => exact (False.elim hPair.layout.2.2)
      | cons parent rest =>
        cases pending with
        | nil => exact (False.elim hPair.layout.2.2)
        | cons p ps => exact paired_completion_child _ _ _ _ _ _ _ _ _ _ hPair residual hService.1.1

theorem source_matches (gaps : BilateralRenewal.Gaps)
    (hg : ∀ n : ℕ, 0 < ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).2) (n : ℕ) :
    Matches ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  induction n with
  | zero => exact matches_initial
  | succ n ih => rw [Function.iterate_succ_apply']; exact matches_next _ ih (hg n)

/-- The assembled parsed tree contains exactly the packet lifetimes
recorded by the actual chronological stack explorer. -/
theorem returned_packet_measure (gaps : BilateralRenewal.Gaps)
    (hClears : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n)
    (hg : ∀ n : ℕ, 0 < ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).2) :
    LCFSPacketLifetime.marked (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1 =
      (LCFSAssemblyPermutation.trace (LCFSParsedTree.root
        (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1)).2 := by
  have hRec := (source_matches gaps hg (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))).paired.records
  have hEmpty := LCFSTreeClock.returned_source_frames_empty gaps hClears
  have hRoot := (LCFSParsedTree.returned_single_tree gaps hClears).1
  change recorded (LCFSPacketParser.ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1) =
    forest (LCFSTreeClock.ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1
      (LCFSPacketParser.ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1 +
        rootsMeasure (LCFSTreeClock.ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.2 at hRec
  rw [hEmpty, hRoot] at hRec
  change recorded (LCFSPacketParser.ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1) = _
  simpa only [forest, rootsMeasure, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero] using hRec

def sourceTrace (gaps : BilateralRenewal.Gaps) : LCFSAssemblyPermutation.Trace :=
  (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0, LCFSPacketLifetime.sourceMarked gaps)

theorem returned_trace_eq_source (gaps : BilateralRenewal.Gaps)
    (hClears : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n)
    (hg : ∀ n : ℕ, 0 < ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).2) :
    LCFSAssemblyPermutation.trace (LCFSParsedTree.root
      (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1) = sourceTrace gaps := by
  apply Prod.ext
  · exact (LCFSParsedTree.returned_single_tree gaps hClears).2
  · rw [← returned_packet_measure gaps hClears hg, LCFSPacketLifetime.returned_marked_eq_source gaps hClears]
    rfl

theorem ae_source_gaps_positive {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate,
      ∀ n : ℕ, 0 < ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).2 :=
  (LCFSTermination.sourceSample_preserving hr).quasiMeasurePreserving.ae
    (LCFSChronologicalRestart.ae_all_gaps_positive (show (0 : ℝ) < rate from hr) (Measure.dirac Queue.initial))

/-- The concrete reversed parsed-tree law is the actual source packet
busy-period law, jointly with its duration/work count. -/
theorem concreteLaw_from_source {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    LCFSTraceCovariance.concreteLaw (rate : ℝ) =
      (EquilibriumExponential.gapProcessLaw rate).map sourceTrace := by
  have hRoot : Measurable (fun sample : LCFSTermination.Raw => LCFSParsedTree.root sample.1.1) :=
    LCFSParsedTree.measurable_root.comp measurable_fst.fst
  unfold LCFSTraceCovariance.concreteLaw LCFSParsedTree.law
  rw [Measure.map_map LCFSAssemblyPermutation.measurable_trace hRoot,
    ← LCFSTermination.returnedLaw_from_source hr,
    Measure.map_map (LCFSAssemblyPermutation.measurable_trace.comp hRoot)
      (LCFSTermination.measurable_returned.comp (LCFSTermination.sourceSample_preserving hr).measurable)]
  apply Measure.map_congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate, ae_source_gaps_positive hr] with gaps hc hg
  exact returned_trace_eq_source gaps (hc 0) hg

theorem source_busy_reversal {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ((EquilibriumExponential.gapProcessLaw rate).map sourceTrace).map LCFSTraceTransform.reverse =
      (EquilibriumExponential.gapProcessLaw rate).map sourceTrace := by
  rw [← concreteLaw_from_source hr hRate]
  exact LCFSTraceUniqueness.concrete_reversal hr hRate

theorem sourceTrace_aemeasurable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    AEMeasurable sourceTrace (EquilibriumExponential.gapProcessLaw rate) := by
  have hm : Measurable (fun gaps : BilateralRenewal.Gaps =>
      LCFSAssemblyPermutation.trace (LCFSParsedTree.root
        (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1)) :=
    LCFSAssemblyPermutation.measurable_trace.comp (LCFSParsedTree.measurable_root.comp
      (measurable_fst.fst.comp (LCFSTermination.measurable_returned.comp
        (LCFSTermination.sourceSample_preserving hr).measurable)))
  apply hm.aemeasurable.congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate, ae_source_gaps_positive hr] with gaps hc hg
  exact returned_trace_eq_source gaps (hc 0) hg

end ButterflyQueues.LCFSParsedPacketAgreement
