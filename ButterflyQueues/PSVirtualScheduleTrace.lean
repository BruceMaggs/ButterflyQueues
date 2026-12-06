module
public import ButterflyQueues.PSVirtualSegment
public import ButterflyQueues.PSVirtualTraceClock
public import ButterflyQueues.PSVirtualSchedule
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualScheduleTrace
open PSServiceDynamics PSVirtualEvolution PSVirtualResiduals PSVirtualTraceClock
open PSRegularTrace (Evolution Step)
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times)
open PSVirtualDepartureTrace (departureTimes)

theorem times_append (t : NNReal) (a b : List Action) : times t (a ++ b) = times t a ++ times (t + elapsed a) b := by
  induction a generalizing t with
  | nil => simp [times, elapsed]
  | cons x rest ih =>
      cases x <;> simp only [List.cons_append, times, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration,
        zero_add, ih, List.cons_append, add_assoc]

theorem departures_append (t : NNReal) (a b : List Action) :
    departureTimes t (a ++ b) = departureTimes t a ++ departureTimes (t + elapsed a) b := by
  induction a generalizing t with
  | nil => simp [departureTimes, elapsed]
  | cons x rest ih =>
      cases x <;> simp only [List.cons_append, departureTimes, LCFSStackReversal.elapsed_cons,
        LCFSStackReversal.Action.duration, zero_add, ih, List.cons_append, add_assoc]

theorem segment_events (born : List NNReal) (s t : NNReal) :
    FiniteCounting.counting (((live born s).filter (fun b => b + 1 ≤ t)).map (fun b => clock born (b + 1))) =
      events (clock born) born s t := by
  unfold live events
  rw [List.filter_filter]
  apply congrArg FiniteCounting.counting
  apply congrArg (List.map (fun b => clock born (b + 1)))
  apply List.filter_congr
  intro b hb
  by_cases hs : s < b + 1 <;> by_cases ht : b + 1 ≤ t <;> simp [hs, ht]

theorem until_trace (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (s t : NNReal)
    (hb : ∀ b ∈ born, b ≤ s) (hst : s ≤ t) :
    ∃ actions : List Action, Evolution (serve 0 (residuals born s)) actions (serve 0 (residuals born t)) ∧
      clock born s + elapsed actions = clock born t ∧ (∀ u, times u actions = []) ∧
      FiniteCounting.counting (departureTimes (clock born s) actions) = events (clock born) born s t := by
  obtain ⟨a, ha, he, hi, hd⟩ := PSVirtualSegment.interval_trace born ho s (t - s) hb
  rw [add_tsub_cancel_of_le hst] at ha he hd
  refine ⟨a, ha, ?_, hi, ?_⟩
  · rw [he, add_tsub_cancel_of_le (clock_monotone born hst)]
  · rw [hd]
    exact segment_events born s t

/-- A complete finite virtual birth schedule yields a genuine PS event
trace with its entire arrival and departure point measures preserved. -/
theorem schedule_trace (arrivals born : List NNReal) (s endpoint : NNReal)
    (hBorn : born.Pairwise (· ≤ ·)) (hArrivals : arrivals.Pairwise (· ≤ ·))
    (hPast : ∀ b ∈ born, b ≤ s) (hFuture : ∀ b ∈ arrivals, s ≤ b)
    (hEnd : s ≤ endpoint) (hEndArrivals : ∀ b ∈ arrivals, b ≤ endpoint) :
    ∃ a : List Action,
      Evolution (serve 0 (residuals born s)) a (serve 0 (residuals (born ++ arrivals) endpoint)) ∧
      clock born s + elapsed a = clock (born ++ arrivals) endpoint ∧
      times (clock born s) a = PSVirtualSchedule.epochs born arrivals ∧
      FiniteCounting.counting (departureTimes (clock born s) a) = events (clock (born ++ arrivals)) (born ++ arrivals) s endpoint := by
  induction arrivals generalizing born s with
  | nil =>
      obtain ⟨a, ha, he, hi, hd⟩ := until_trace born hBorn s endpoint hPast hEnd
      exact ⟨a, by simpa using ha, by simpa using he, hi _, by simpa using hd⟩
  | cons t rest ih =>
      have hst := hFuture t (by simp)
      have htEnd := hEndArrivals t (by simp)
      have hbNew : (born ++ [t]).Pairwise (· ≤ ·) := by
        apply List.pairwise_append.mpr
        refine ⟨hBorn, by simp, ?_⟩
        intro b hb a ha
        have he : a = t := by simpa using ha
        subst a
        exact (hPast b hb).trans hst
      have hpNew : ∀ b ∈ born ++ [t], b ≤ t := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact (hPast b hb).trans hst
        · have he : b = t := by simpa using hb
          exact he.le
      have hfNew : ∀ b ∈ rest, t ≤ b := (List.pairwise_cons.mp hArrivals).1
      have heNew : ∀ b ∈ rest, b ≤ endpoint := fun b hb => hEndArrivals b (by simp [hb])
      obtain ⟨a, ha, he, hi, hd⟩ := until_trace born hBorn s t hPast hst
      obtain ⟨b, hb, heB, hiB, hdB⟩ := ih (born ++ [t]) t hbNew (List.pairwise_cons.mp hArrivals).2 hpNew hfNew htEnd heNew
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hb heB hdB
      rw [PSVirtualSchedule.clock_arrival] at heB hiB hdB
      have hArrival : Evolution (serve 0 (residuals born t)) [.arrival]
          (serve 0 (residuals (born ++ [t]) t)) := by
        rw [PSVirtualEvolution.residuals_arrival, PSNormalization.serve_zero_append_one]
        exact Evolution.cons (Step.arrival _) (Evolution.nil _)
      refine ⟨a ++ (.arrival :: b), ha.append (hArrival.append hb), ?_, ?_, ?_⟩
      · simp only [LCFSStackReversal.elapsed_append, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration, zero_add]
        rw [← add_assoc, he]
        exact heB
      · rw [times_append, hi _, List.nil_append, times, he, hiB]
        rfl
      · rw [departures_append, counting_append, hd, departureTimes, he, hdB]
        have hfAll : ∀ b ∈ t :: rest, t ≤ b := by
          intro b h
          rcases List.mem_cons.mp h with hh | hh
          · exact hh.ge
          · exact hfNew b hh
        rw [← events_prefix born (t :: rest) s t hfAll]
        exact events_split (clock (born ++ t :: rest)) (born ++ t :: rest) s t endpoint hst htEnd

theorem epochs_eq_map (born arrivals : List NNReal) (ho : arrivals.Pairwise (· ≤ ·)) :
    PSVirtualSchedule.epochs born arrivals = arrivals.map (clock (born ++ arrivals)) := by
  induction arrivals generalizing born with
  | nil => rfl
  | cons t rest ih =>
      rw [PSVirtualSchedule.epochs, List.map_cons]
      congr 1
      · symm
        apply clock_prefix born (t :: rest) t t _ le_rfl
        intro b hb
        rcases List.mem_cons.mp hb with he | hb
        · exact he.ge
        · exact (List.pairwise_cons.mp ho).1 b hb
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ih (born ++ [t]) (List.pairwise_cons.mp ho).2

theorem normalized_finished (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (endpoint : NNReal)
    (hAll : ∀ b ∈ born, b + 1 ≤ endpoint) : serve 0 (residuals born endpoint) = [] := by
  have hZero : (residuals born endpoint).sum = 0 := by
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    have hbe : b ≤ endpoint := (le_add_of_nonneg_right zero_le_one).trans (hAll b hb)
    have hh : 1 ≤ endpoint - b := (le_tsub_iff_right hbe).mpr (by simpa only [add_comm] using hAll b hb)
    exact tsub_eq_zero_of_le hh
  exact serve_empty_of_sum_le (residuals born endpoint).length _ le_rfl (residuals_ordered ho endpoint) 0 hZero.le

theorem clock_finished (born : List NNReal) (endpoint : NNReal)
    (hAll : ∀ b ∈ born, b + 1 ≤ endpoint) : clock born endpoint = (born.length : NNReal) := by
  unfold clock
  have he : born.map (fun b => min 1 (endpoint - b)) = born.map (fun _ => (1 : NNReal)) := by
    apply List.map_congr_left
    intro b hb
    apply min_eq_left
    have hbe : b ≤ endpoint := (le_add_of_nonneg_right zero_le_one).trans (hAll b hb)
    exact (le_tsub_iff_right hbe).mpr (by simpa only [add_comm] using hAll b hb)
  rw [he]
  simp

/-- Every finite virtual unit-job pattern has a completed physical PS
trace with exactly its arrival and departure measures and total work. -/
theorem complete_trace (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (endpoint : NNReal)
    (hAll : ∀ b ∈ born, b + 1 ≤ endpoint) :
    ∃ a : List Action, Evolution [] a [] ∧ elapsed a = (born.length : NNReal) ∧
      times 0 a = born.map (clock born) ∧
      FiniteCounting.counting (departureTimes 0 a) =
        FiniteCounting.counting (born.map (fun b => clock born (b + 1))) := by
  obtain ⟨a, ha, he, hi, hd⟩ := schedule_trace born [] 0 endpoint (by simp) ho (by simp)
    (fun b hb => bot_le) bot_le (fun b hb => (le_add_of_nonneg_right zero_le_one).trans (hAll b hb))
  simp only [residuals, List.map_nil, serve_nil, List.nil_append] at ha he hd
  change Evolution [] a (serve 0 (residuals born endpoint)) at ha
  rw [normalized_finished born ho endpoint hAll] at ha
  have hClock0 : clock [] 0 = 0 := rfl
  rw [hClock0, zero_add, clock_finished born endpoint hAll] at he
  rw [hClock0, epochs_eq_map [] born ho] at hi
  simp only [List.nil_append] at hi
  rw [hClock0] at hd
  have hFilter : born.filter (fun b => (0 : NNReal) < b + 1 ∧ b + 1 ≤ endpoint) = born := by
    apply List.filter_eq_self.mpr
    intro b hb
    have hp : (0 : NNReal) < b + 1 := lt_of_le_of_lt bot_le (lt_add_of_pos_right b zero_lt_one)
    simp [hp, hAll b hb]
  refine ⟨a, ha, he, hi, ?_⟩
  simpa only [events, hFilter] using hd
end ButterflyQueues.PSVirtualScheduleTrace