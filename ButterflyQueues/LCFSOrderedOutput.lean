module
public import ButterflyQueues.LCFSEmptyExtension
public import ButterflyQueues.OrderedNatPoints
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSOrderedOutput
open BilateralRenewal LCFSDepartureRanks LCFSContinuingExplorer LCFSPacketParser LCFSContinuingClock

/-- Real-valued chronological departure ranks, on regular clearing inputs. -/
def time (gaps : Gaps) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ n, k < (completed gaps n).length then (raw gaps (Nat.find h)).1.1.2.1 else 0

theorem coe_time (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (k : ℕ) :
    (time gaps k : ArrivalTime) = departure gaps k := by
  simp only [time, departure, dite_eq_left (exists_completed_prefix gaps hGaps hFuture hClears k)]

theorem time_monotone (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) : Monotone (time gaps) := by
  intro i j hij
  apply WithTop.coe_le_coe.mp
  rw [coe_time gaps hGaps hFuture hClears i, coe_time gaps hGaps hFuture hClears j]
  exact departure_monotone gaps hGaps hij

theorem time_lower (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (k : ℕ) :
    (k : ℝ) + 1 ≤ time gaps k := by
  apply WithTop.coe_le_coe.mp
  rw [coe_time gaps hGaps hFuture hClears k]
  exact (fifoDepartureTime_rank_lower _ k).trans
    (LCFSEmptyExtension.fifo_le_departure gaps hGaps hFuture hClears k)

theorem time_future (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) :
    Tendsto (time gaps) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNat : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h := time_lower gaps hGaps hFuture hClears n
  linarith

theorem completed_length_monotone (gaps : Gaps) :
    Monotone (fun n => (completed gaps n).length) := by
  apply monotone_nat_of_le_succ
  intro n
  have hConsume (event : Event) (state : State) : state.2.2.length ≤ (consume event state).2.2.length := by
    unfold consume
    split_ifs <;> simp
  unfold completed raw
  rw [Function.iterate_succ_apply']
  by_cases ha : arrives ((next^[n]) (LCFSTermination.sourceSample gaps))
  · rw [LCFSContinuingPackets.parser_arrival ha]
    exact hConsume _ _
  · rw [LCFSContinuingPackets.parser_completion ha]
    exact hConsume _ _

theorem time_le_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ) (hBefore : (raw gaps n).1.1.2.1 ≤ T)
    (hAfter : T < (next (raw gaps n)).1.1.2.1) (k : ℕ) :
    time gaps k ≤ T ↔ k < (completed gaps n).length := by
  have h := exists_completed_prefix gaps hGaps hFuture hClears k
  rw [time, dite_eq_left h]
  constructor
  · intro ht
    have hIndex : Nat.find h ≤ n := by
      by_contra hn
      have hClock := clock_monotone gaps hGaps (show n + 1 ≤ Nat.find h by omega)
      have hRaw : raw gaps (n + 1) = next (raw gaps n) := by
        unfold raw
        rw [Function.iterate_succ_apply']
      dsimp only at hClock
      rw [hRaw] at hClock
      exact not_le_of_gt hAfter (hClock.trans ht)
    exact (Nat.find_spec h).trans_le (completed_length_monotone gaps hIndex)
  · intro hk
    exact (clock_monotone gaps hGaps (Nat.find_min' h hk)).trans hBefore

theorem recorded_nat_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ) (hBefore : (raw gaps n).1.1.2.1 ≤ T)
    (hAfter : T < (next (raw gaps n)).1.1.2.1) :
    FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures (raw gaps n).1.1.2.2) =
      (LCFSRecordedDepartures.natDepartures gaps).restrict (Iic T) := by
  have hNext := LCFSRecordedDepartures.recorded_eq_nat_restrict gaps hGaps hClears (n + 1)
  rw [Function.iterate_succ_apply'] at hNext
  change FiniteCounting.counting
    (LCFSFiniteReconstruction.observedDepartures (next (raw gaps n)).1.1.2.2) =
      (LCFSRecordedDepartures.natDepartures gaps).restrict (Iic (next (raw gaps n)).1.1.2.1) at hNext
  have hRestrict := congrArg (fun μ : Measure ℝ => μ.restrict (Iic T)) hNext
  have hInter : Iic T ∩ Iic (next (raw gaps n)).1.1.2.1 = Iic T :=
    inter_eq_left.mpr (fun _ ht => ht.trans hAfter.le)
  rw [Measure.restrict_restrict measurableSet_Iic, hInter] at hRestrict
  have hOld : ∀ t ∈ LCFSFiniteReconstruction.observedDepartures (raw gaps n).1.1.2.2, t ≤ T := by
    intro t ht
    obtain ⟨event, he, hEq⟩ := LCFSContinuingRecords.observed_departure_mem ht
    rw [← hEq]
    exact (LCFSContinuingRecords.history_events_bounded gaps hGaps n event he).trans hBefore
  exact (LCFSObservationDepartures.next_records_restrict (raw gaps n) T hAfter hOld).symm.trans hRestrict
theorem rank_count_at_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ) (hBefore : (raw gaps n).1.1.2.1 ≤ T)
    (hAfter : T < (next (raw gaps n)).1.1.2.1) :
    FiniteCountingWindows.natMeasure (time gaps) (Iic T) = ((completed gaps n).length : ℝ≥0∞) := by
  classical
  unfold FiniteCountingWindows.natMeasure
  rw [Measure.sum_apply _ measurableSet_Iic]
  have hTime := time_le_cut gaps hGaps hFuture hClears n T hBefore hAfter
  simp only [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, Pi.one_apply, mem_Iic, hTime]
  rw [tsum_eq_sum (s := Finset.range (completed gaps n).length) (fun k hk => by
    simp only [Finset.mem_range] at hk
    simp only [hk, ite_false])]
  simp
  rw [Finset.filter_eq_self.mpr (fun x hx => Finset.mem_range.mp hx), Finset.card_range]

theorem source_count_at_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ) (hBefore : (raw gaps n).1.1.2.1 ≤ T)
    (hAfter : T < (next (raw gaps n)).1.1.2.1) :
    LCFSRecordedDepartures.natDepartures gaps (Iic T) = ((completed gaps n).length : ℝ≥0∞) := by
  have h := congrArg (fun μ : Measure ℝ => μ univ)
    (recorded_nat_cut gaps hGaps hClears n T hBefore hAfter)
  have hMatch := (LCFSContinuingRecords.source_records gaps hGaps n).2
  change LCFSChronologicalDepartures.completionTimes (raw gaps n).1.1 =
    LCFSFiniteReconstruction.observedDepartures (raw gaps n).1.1.2.2 at hMatch
  have hLength := congrArg List.length hMatch
  change ((completed gaps n).map (fun packet => packet.2.2)).length = _ at hLength
  simp only [List.length_map] at hLength
  rw [RealRationalCounts.counting_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [← hLength] at h
  exact h.symm

theorem positive_count_negative (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (T : ℝ) (hT : T < 0) :
    FiniteCountingWindows.natMeasure f (Iic T) = 0 := by
  unfold FiniteCountingWindows.natMeasure
  rw [Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_iff]
  intro n
  simp only [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, Pi.one_apply, mem_Iic,
    not_le.mpr (hT.trans (hf n)), ite_false]

theorem counts_eq (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (T : ℝ) :
    FiniteCountingWindows.natMeasure (time gaps) (Iic T) =
      LCFSRecordedDepartures.natDepartures gaps (Iic T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨n, hBefore, hAfter⟩ := LCFSObservationCut.exists_straddling gaps hGaps hFuture T hT
    exact (rank_count_at_cut gaps hGaps hFuture hClears n T hBefore hAfter).trans
      (source_count_at_cut gaps hGaps hClears n T hBefore hAfter).symm
  · rw [positive_count_negative (time gaps) (fun n => by
      have h := time_lower gaps hGaps hFuture hClears n
      linarith [Nat.cast_nonneg (α := ℝ) n]) T (lt_of_not_ge hT)]
    exact (positive_count_negative _ (LCFSEmptyRoot.nat_departures_positive gaps) T (lt_of_not_ge hT)).symm

/-- The ordered departure stream has exactly the physical replay point
measure, with all chronological ranks and multiplicities retained. -/
theorem points_eq (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) :
    FiniteCountingWindows.natMeasure (time gaps) = LCFSRecordedDepartures.natDepartures gaps := by
  have hFinite (T : ℝ) : FiniteCountingWindows.natMeasure (time gaps) (Iic T) < ⊤ := by
    obtain ⟨N, hN⟩ := ((time_future gaps hGaps hFuture hClears).eventually (eventually_gt_atTop T)).exists
    exact lt_of_le_of_lt (OrderedNatPoints.count_upper (time_monotone gaps hGaps hFuture hClears) T N hN)
      (ENNReal.natCast_lt_top N)
  apply Measure.ext_of_Ioc'
  · intro a b hab
    exact (lt_of_le_of_lt (measure_mono (show Ioc a b ⊆ Iic b from fun _ hx => hx.2)) (hFinite b)).ne
  · intro a b hab
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,
      measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,
      counts_eq gaps hGaps hFuture hClears a, counts_eq gaps hGaps hFuture hClears b]
    · rw [← counts_eq gaps hGaps hFuture hClears a]
      exact (hFinite a).ne
    · exact (hFinite a).ne
theorem measurable_next : Measurable LCFSContinuingExplorer.next := by
  have hArrival : Measurable (LCFSEventIteration.eventMap LCFSEventIteration.Queue.threshold
      LCFSEventIteration.Queue.complete LCFSEventIteration.Queue.arrive true) := by
    change Measurable (fun sample : LCFSTermination.Raw =>
      ((LCFSEventIteration.Queue.arrive (sample.1.1, sample.2), fun k : ℕ => sample.1.2 (k + 1)), sample.1.2 0))
    exact ((LCFSEventIteration.Queue.measurable_arrive.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).comp measurable_fst.snd))).prodMk
        ((measurable_pi_apply 0).comp measurable_fst.snd)
  unfold LCFSContinuingExplorer.next
  exact Measurable.ite LCFSTermination.measurableSet_done hArrival LCFSTermination.measurable_next

theorem measurable_sourceSample : Measurable LCFSTermination.sourceSample := by
  change Measurable (fun gaps : Gaps => ((LCFSEventIteration.Queue.initial,
    fun n : ℕ => (gaps ((n : ℤ) + 1) : ℝ)), (gaps 0 : ℝ)))
  have hGap : Measurable (fun gaps : Gaps => (gaps 0 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_pi_apply (0 : ℤ))
  have hTail : Measurable (fun gaps : Gaps => fun n : ℕ => (gaps ((n : ℤ) + 1) : ℝ)) :=
    measurable_pi_iff.mpr (fun n => measurable_coe_nnreal_real.comp (measurable_pi_apply ((n : ℤ) + 1)))
  exact (measurable_const.prodMk hTail).prodMk hGap

theorem measurable_raw (n : ℕ) : Measurable (fun gaps => raw gaps n) :=
  (measurable_next.iterate n).comp measurable_sourceSample

theorem measurable_completed_length (n : ℕ) : Measurable (fun gaps => (completed gaps n).length) :=
  FiniteListSpace.measurable_length.comp
    (measurable_snd.snd.comp (LCFSPacketParser.measurable_ofHistory.comp
      (measurable_fst.fst.comp (measurable_raw n))))

/-- Chronological rank times are measurable functions of the complete
source, including the harmless default on irregular inputs. -/
theorem measurable_time (k : ℕ) : Measurable (fun gaps => time gaps k) := by
  classical
  let predicate (gaps : Gaps) (n : ℕ) := k < (completed gaps n).length
  have hPred (n : ℕ) : MeasurableSet {gaps | predicate gaps n} :=
    measurableSet_lt measurable_const (measurable_completed_length n)
  have hIndex := BilateralSelection.measurable_nth predicate hPred 0
  have hClock (n : ℕ) : Measurable (fun gaps => (raw gaps n).1.1.2.1) :=
    measurable_fst.fst.snd.fst.comp (measurable_raw n)
  have hEval := FiniteListSpace.measurable_eval _ hClock _ hIndex
  have hExists : MeasurableSet {gaps | ∃ n, predicate gaps n} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hPred
  have hMeas : Measurable (fun gaps : Gaps => if ∃ n, predicate gaps n then
      (raw gaps (Nat.nth (predicate gaps) 0)).1.1.2.1 else (0 : ℝ)) :=
    Measurable.ite hExists hEval measurable_const
  convert hMeas using 1
  funext gaps
  by_cases h : ∃ n, predicate gaps n
  · simp only [time, predicate, dite_eq_left h, ite_eq_left h, Nat.nth_zero_of_exists h]
  · simp only [time, predicate, dite_eq_right h, ite_eq_right h]
end ButterflyQueues.LCFSOrderedOutput
