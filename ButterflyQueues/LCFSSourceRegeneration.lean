module
public import ButterflyQueues.LCFSInfiniteRegeneration
public import ButterflyQueues.LCFSParsedPacketAgreement

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSSourceRegeneration
open LCFSTermination LCFSEventIteration BilateralRenewal LCFSBusyRegeneration
open LCFSInfiniteRegeneration

/-- At the actual first clearing, the unused innovations begin at the next
arrival identity, and the residual gap is the following idle interval. -/
theorem returned_source_input (gaps : Gaps)
    (hClears : ∃ n, LCFSSourcePaths.Clears (anchor gaps) 0 n) :
    (∀ k, (returned (sourceSample gaps)).1.2 k =
      (gaps ((LCFSSourcePaths.busyCount (anchor gaps) 0 : ℤ) + k) : ℝ)) ∧
    (returned (sourceSample gaps)).2 =
      anchor gaps (LCFSSourcePaths.busyCount (anchor gaps) 0 : ℤ) -
        (LCFSSourcePaths.busyCount (anchor gaps) 0 : ℝ) := by
  let N := LCFSSourcePaths.busyCount (anchor gaps) 0
  let sample := sourceSample gaps
  let state := (trackedNext^[returnIndex sample]) (initial (sourceTail gaps) (gaps 0 : ℝ))
  have hGood : Good (sourceTail gaps) (gaps 0 : ℝ) N state :=
    good_iterate _ _ N (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _)
      (fun k => NNReal.coe_nonneg _) (source_clearing_bound gaps hClears) _
  have hProjection : state.1 = returned sample := tracked_iterate_fst _ _
  have hDone : done (returned sample) :=
    (returnIndex_spec (by obtain ⟨n, hn, _⟩ := source_busy_terminates gaps hClears; exact ⟨n, hn⟩)).1
  have hNil : state.1.1.1.1 = [] := by
    apply List.length_eq_zero_iff.mp
    change done state.1
    rw [hProjection]
    exact hDone
  have hTime : state.1.1.1.2.1 = (N : ℝ) := by
    rw [hProjection]
    exact (returned_source_time gaps hClears).trans (by simp [LCFSSourcePaths.departure, N])
  have hWork := hGood.work
  rw [hNil, List.sum_nil, NNReal.coe_zero, zero_add] at hWork
  have hCount : state.2 + 1 = N := by
    exact_mod_cast (show (state.2 : ℝ) + 1 = (N : ℝ) by linarith)
  constructor
  · intro k
    have hUnused := hGood.unused k
    rw [hProjection] at hUnused
    change (returned sample).1.2 k = _
    rw [hUnused]
    unfold sourceTail
    congr 2
    omega
  · have hDeadline := hGood.deadline
    rw [← source_epoch, hCount, hTime] at hDeadline
    rw [hProjection] at hDeadline
    change (returned sample).2 = _
    linarith

theorem restart_source (gaps : Gaps)
    (hClears : ∃ n, LCFSSourcePaths.Clears (anchor gaps) 0 n) :
    restart (sourceSample gaps) = sourceSample
      (fun i => gaps (i + (LCFSSourcePaths.busyCount (anchor gaps) 0 : ℤ))) := by
  have hTail := (returned_source_input gaps hClears).1
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext k
      change (returned (sourceSample gaps)).1.2 (k + 1) = _
      rw [hTail]
      unfold sourceSample sourceTail
      congr 2
      omega
  · change (returned (sourceSample gaps)).1.2 0 = _
    rw [hTail]
    congr 2
    omega

def shifted (gaps : Gaps) (j : ℤ) : Gaps := fun i => gaps (i + j)

theorem busyCount_shifted (gaps : Gaps) (j : ℤ) :
    LCFSSourcePaths.busyCount (anchor (shifted gaps j)) 0 =
      LCFSSourcePaths.busyCount (anchor gaps) j := by
  have hAnchor : anchor (shifted gaps j) =
      fun i => anchor gaps (i + j) + (-anchor gaps j) := by
    funext i
    exact (anchor_relabel gaps j i).trans (sub_eq_add_neg _ _)
  rw [hAnchor, LCFSSourcePaths.busyCount_translate,
    LCFSSourcePaths.busyCount_relabel, zero_add]

theorem clears_shifted (gaps : Gaps) (j : ℤ)
    (hc : ∃ n, LCFSSourcePaths.Clears (anchor gaps) j n) :
    ∃ n, LCFSSourcePaths.Clears (anchor (shifted gaps j)) 0 n := by
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, ?_⟩
  unfold LCFSSourcePaths.Clears at hn ⊢
  change anchor (fun i => gaps (i + j)) 0 + _ ≤ anchor (fun i => gaps (i + j)) _
  rw [anchor_relabel, anchor_relabel]
  simp only [zero_add]
  rw [show ((n + 1 : ℕ) : ℤ) + j = j + ((n + 1 : ℕ) : ℤ) by omega]
  linarith

/-- Arrival index of each successive busy-period root in the original source. -/
def boundary (gaps : Gaps) : ℕ → ℕ
  | 0 => 0
  | n + 1 => boundary gaps n + LCFSSourcePaths.busyCount (anchor gaps) (boundary gaps n : ℤ)

theorem boundary_strictMono (gaps : Gaps) : StrictMono (boundary gaps) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Nat.lt_add_of_pos_right (LCFSSourcePaths.busyCount_positive _ _)

theorem restart_iterate_source (gaps : Gaps)
    (hClears : ∀ j, ∃ n, LCFSSourcePaths.Clears (anchor gaps) j n) (n : ℕ) :
    restart^[n] (sourceSample gaps) = sourceSample (shifted gaps (boundary gaps n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      restart_source _ (clears_shifted gaps _ (hClears _)), busyCount_shifted]
    congr 1
    funext i
    unfold shifted
    congr 1
    simp only [boundary, Nat.cast_add]
    omega

/-- The actual extracted block uses exactly the source packet trace at its
chronological root, and its idle interval ends at the next such root. -/
theorem cycle_source (gaps : Gaps)
    (hClears : ∀ j, ∃ n, LCFSSourcePaths.Clears (anchor gaps) j n)
    (hg : ∀ j : ℤ, ∀ k : ℕ,
      0 < ((LCFSTermination.next^[k]) (sourceSample (shifted gaps j))).2) (n : ℕ) :
    cycles (sourceSample gaps) n =
      (LCFSParsedPacketAgreement.sourceTrace (shifted gaps (boundary gaps n : ℤ)),
        anchor gaps (boundary gaps (n + 1) : ℤ) - anchor gaps (boundary gaps n : ℤ) -
          (LCFSSourcePaths.busyCount (anchor gaps) (boundary gaps n : ℤ) : ℝ)) := by
  unfold cycles
  rw [restart_iterate_source gaps hClears n]
  apply Prod.ext
  · exact LCFSParsedPacketAgreement.returned_trace_eq_source _
      (clears_shifted gaps _ (hClears _)) (hg _)
  · change (returned (sourceSample (shifted gaps (boundary gaps n : ℤ)))).2 = _
    rw [(returned_source_input _ (clears_shifted gaps _ (hClears _))).2,
      busyCount_shifted]
    unfold shifted
    rw [anchor_relabel]
    simp only [boundary, Nat.cast_add]
    congr 2
    rw [add_comm]

theorem shifted_preserving {rate : ℝ≥0} (hr : 0 < rate) (j : ℤ) :
    MeasurePreserving (fun gaps => shifted gaps j)
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.gapProcessLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  exact ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + j)),
    Measure.map_infinitePi_infinitePi_of_inj (fun i k h => by omega)⟩

theorem ae_all_shifted_explored_positive {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate, ∀ j : ℤ, ∀ k : ℕ,
      0 < ((LCFSTermination.next^[k]) (sourceSample (shifted gaps j))).2 := by
  apply ae_all_iff.mpr
  intro j
  exact (shifted_preserving hr j).quasiMeasurePreserving.ae
    (LCFSParsedPacketAgreement.ae_source_gaps_positive hr)

/-- Successive blocks read directly from the original indexed source,
with packet lifetimes measured relative to each chronological busy root. -/
def sourceBlocks (gaps : Gaps) (n : ℕ) : Block :=
  (LCFSParsedPacketAgreement.sourceTrace (shifted gaps (boundary gaps n : ℤ)),
    anchor gaps (boundary gaps (n + 1) : ℤ) - anchor gaps (boundary gaps n : ℤ) -
      (LCFSSourcePaths.busyCount (anchor gaps) (boundary gaps n : ℤ) : ℝ))

theorem ae_sourceBlocks_eq {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    sourceBlocks =ᵐ[EquilibriumExponential.gapProcessLaw rate] cycles ∘ sourceSample := by
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate,
    ae_all_shifted_explored_positive hr] with gaps hc hg
  funext n
  exact (cycle_source gaps hc hg n).symm

/-- The complete chronological busy-root decomposition of the external
source has the iid concrete busy-trace/exponential-idle law. -/
theorem sourceBlocks_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (EquilibriumExponential.gapProcessLaw rate).map sourceBlocks =
      Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ)) := by
  have hp := (cycles_preserving hr hRate).comp (sourceSample_preserving hr)
  rw [← hp.map_eq]
  exact Measure.map_congr (ae_sourceBlocks_eq hr hRate)

theorem sourceBlocks_aemeasurable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    AEMeasurable sourceBlocks (EquilibriumExponential.gapProcessLaw rate) := by
  have hp := (cycles_preserving hr hRate).comp (sourceSample_preserving hr)
  exact hp.measurable.aemeasurable.congr (ae_sourceBlocks_eq hr hRate).symm
/-- Calendar time of a cycle root when concatenating busy and idle durations. -/
def blockEpoch (blocks : ℕ → Block) : ℕ → ℝ
  | 0 => 0
  | n + 1 => blockEpoch blocks n + (blocks n).1.1 + (blocks n).2

/-- Concatenation uses the original source's exact root epochs, rather
than just clocks with the same distribution or expected increments. -/
theorem sourceBlocks_epoch (gaps : Gaps) (n : ℕ) :
    blockEpoch (sourceBlocks gaps) n = anchor gaps (boundary gaps n : ℤ) := by
  induction n with
  | zero => simp [blockEpoch, boundary]
  | succ n ih =>
    rw [blockEpoch, ih]
    have hCount : (sourceBlocks gaps n).1.1 =
        LCFSSourcePaths.busyCount (anchor gaps) (boundary gaps n : ℤ) :=
      busyCount_shifted gaps _
    rw [hCount]
    change anchor gaps (boundary gaps n : ℤ) + _ +
      (anchor gaps (boundary gaps (n + 1) : ℤ) - anchor gaps (boundary gaps n : ℤ) - _) = _
    ring

theorem ae_extracted_epoch {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate, ∀ n,
      blockEpoch (cycles (sourceSample gaps)) n = anchor gaps (boundary gaps n : ℤ) := by
  filter_upwards [ae_sourceBlocks_eq hr hRate] with gaps hg
  intro n
  change sourceBlocks gaps = cycles (sourceSample gaps) at hg
  rw [← hg]
  exact sourceBlocks_epoch gaps n
theorem departure_shifted (gaps : Gaps) (j i : ℤ) :
    LCFSSourcePaths.departure (anchor (shifted gaps j)) i =
      LCFSSourcePaths.departure (anchor gaps) (i + j) - anchor gaps j := by
  have hAnchor : anchor (shifted gaps j) =
      fun i => anchor gaps (i + j) + (-anchor gaps j) := by
    funext k
    exact (anchor_relabel gaps j k).trans (sub_eq_add_neg _ _)
  rw [hAnchor, LCFSSourcePaths.departure_translate, LCFSSourcePaths.departure_relabel]
  rfl

/-- Translating a local busy-period trace back to calendar time retains
exactly the original packets and their paired arrival/departure epochs. -/
theorem shifted_packet_block (gaps : Gaps) (j : ℤ) :
    LCFSTraceTransform.shift (anchor gaps j, LCFSPacketLifetime.sourceMarked (shifted gaps j)) =
      FiniteCounting.counting
        ((List.range (LCFSSourcePaths.busyCount (anchor gaps) j)).map (fun k : ℕ =>
          (anchor gaps ((k : ℤ) + j), LCFSSourcePaths.departure (anchor gaps) ((k : ℤ) + j)))) := by
  have hFinite : IsFiniteMeasure (LCFSPacketLifetime.sourceMarked (shifted gaps j)) :=
    LCFSTraceTransform.counting_finite _
  have hMap : Measurable (fun point : ℝ × ℝ =>
      (point.1 + anchor gaps j, point.2 + anchor gaps j)) :=
    (measurable_fst.add_const _).prodMk (measurable_snd.add_const _)
  rw [LCFSTraceTransform.shift_eq]
  unfold LCFSPacketLifetime.sourceMarked
  rw [← FiniteCounting.counting_map _ _ hMap, List.map_map, busyCount_shifted]
  apply congrArg FiniteCounting.counting
  apply List.map_congr_left
  intro k _
  ext
  · change anchor (fun i => gaps (i + j)) (k : ℤ) + anchor gaps j = _
    rw [anchor_relabel, sub_add_cancel]
  · change LCFSSourcePaths.departure (anchor (shifted gaps j)) (k : ℤ) + anchor gaps j = _
    rw [departure_shifted, sub_add_cancel]
theorem counting_append {E : Type*} [MeasurableSpace E] [Inhabited E]
    (left right : List E) :
    FiniteCounting.counting (left ++ right) =
      FiniteCounting.counting left + FiniteCounting.counting right := by
  induction left with
  | nil => simp only [List.nil_append, LCFSChildRelabel.counting_nil, zero_add]
  | cons a rest ih =>
    simp only [List.cons_append, LCFSChildRelabel.counting_cons, ih, add_assoc]

def prefixPackets (gaps : Gaps) (n : ℕ) : Measure (ℝ × ℝ) :=
  FiniteCounting.counting ((List.range n).map (fun k : ℕ =>
    (anchor gaps (k : ℤ), LCFSSourcePaths.departure (anchor gaps) (k : ℤ))))

/-- Every finite concatenation of complete source blocks equals exactly
the original prefix of packets, with both lifetime endpoints retained. -/
theorem sourceBlocks_prefix_packets (gaps : Gaps) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      LCFSTraceTransform.shift (blockEpoch (sourceBlocks gaps) i, (sourceBlocks gaps i).1.2)) =
      prefixPackets gaps (boundary gaps n) := by
  induction n with
  | zero => simp [boundary, prefixPackets, LCFSChildRelabel.counting_nil]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sourceBlocks_epoch]
    change prefixPackets gaps (boundary gaps n) +
      LCFSTraceTransform.shift (anchor gaps (boundary gaps n : ℤ),
        LCFSPacketLifetime.sourceMarked (shifted gaps (boundary gaps n : ℤ))) = _
    rw [shifted_packet_block]
    unfold prefixPackets
    rw [boundary, List.range_add, List.map_append, counting_append, List.map_map]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, Nat.cast_add]
    rw [add_comm (boundary gaps n : ℤ) (k : ℤ)]
theorem prefixPackets_eq_sum (gaps : Gaps) (n : ℕ) :
    prefixPackets gaps n = ∑ i ∈ Finset.range n,
      Measure.dirac (anchor gaps (i : ℤ), LCFSSourcePaths.departure (anchor gaps) (i : ℤ)) := by
  induction n with
  | zero => simp [prefixPackets, LCFSChildRelabel.counting_nil]
  | succ n ih =>
    unfold prefixPackets
    rw [List.range_succ, List.map_append, counting_append]
    change prefixPackets gaps n + FiniteCounting.counting [_] = _
    rw [ih, Finset.sum_range_succ]
    simp only [LCFSChildRelabel.counting_cons, LCFSChildRelabel.counting_nil, add_zero]

/-- Concatenating all chronological busy blocks reconstructs the complete
future packet-lifetime measure of the original source. -/
theorem sourceBlocks_future_packets (gaps : Gaps) :
    Measure.sum (fun i =>
      LCFSTraceTransform.shift (blockEpoch (sourceBlocks gaps) i, (sourceBlocks gaps i).1.2)) =
    Measure.sum (fun i : ℕ => Measure.dirac
      (anchor gaps (i : ℤ), LCFSSourcePaths.departure (anchor gaps) (i : ℤ))) := by
  ext events hEvents
  simp only [Measure.sum_apply _ hEvents]
  rw [ENNReal.tsum_eq_iSup_nat,
    ENNReal.tsum_eq_iSup_nat' (boundary_strictMono gaps).tendsto_atTop]
  apply iSup_congr
  intro n
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ events) (sourceBlocks_prefix_packets gaps n)
  rw [prefixPackets_eq_sum] at h
  have hApply (f : ℕ → Measure (ℝ × ℝ)) (m : ℕ) :
      (∑ i ∈ Finset.range m, f i) events = ∑ i ∈ Finset.range m, (f i) events := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Finset.sum_range_succ, add_apply, ih]
  simpa only [hApply] using h

/-- The actual source explorer's infinitely many extracted packet blocks
reconstruct the original future packet path almost surely. -/
theorem ae_extracted_future_packets {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate,
      Measure.sum (fun i => LCFSTraceTransform.shift
        (blockEpoch (cycles (sourceSample gaps)) i, (cycles (sourceSample gaps) i).1.2)) =
      Measure.sum (fun i : ℕ => Measure.dirac
        (anchor gaps (i : ℤ), LCFSSourcePaths.departure (anchor gaps) (i : ℤ))) := by
  filter_upwards [ae_sourceBlocks_eq hr hRate] with gaps hg
  change sourceBlocks gaps = cycles (sourceSample gaps) at hg
  rw [← hg]
  exact sourceBlocks_future_packets gaps
def futurePackets (blocks : ℕ → Block) : Measure (ℝ × ℝ) :=
  Measure.sum (fun i => LCFSTraceTransform.shift (blockEpoch blocks i, (blocks i).1.2))

theorem measurable_blockEpoch (n : ℕ) : Measurable (fun blocks => blockEpoch blocks n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.add ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      (measurable_pi_apply n).fst.fst)).add (measurable_pi_apply n).snd

theorem measurable_futurePackets : Measurable futurePackets := by
  apply FiniteCounting.measurable_sum
  intro i
  exact LCFSTraceTransform.measurable_shift.comp
    ((measurable_blockEpoch i).prodMk (measurable_pi_apply i).fst.snd)

/-- At a busy-period root, the full future source packet path has exactly
the law obtained by concatenating iid actual busy traces and idle gaps. -/
theorem future_packet_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (EquilibriumExponential.gapProcessLaw rate).map (fun gaps =>
      Measure.sum (fun i : ℕ => Measure.dirac
        (anchor gaps (i : ℤ), LCFSSourcePaths.departure (anchor gaps) (i : ℤ)))) =
    (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))).map futurePackets := by
  have hp := (cycles_preserving hr hRate).comp (sourceSample_preserving hr)
  rw [← hp.map_eq, Measure.map_map measurable_futurePackets hp.measurable]
  apply Measure.map_congr
  filter_upwards [ae_extracted_future_packets hr hRate] with gaps hg
  exact hg.symm
end ButterflyQueues.LCFSSourceRegeneration