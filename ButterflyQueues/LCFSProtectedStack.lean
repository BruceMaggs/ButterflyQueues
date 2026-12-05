module
public import ButterflyQueues.LCFSStoppedLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped NNReal
noncomputable section

namespace ButterflyQueues.LCFSResidualStack

/-- A suffix receives service precisely after all work above it has finished. -/
theorem serve_append (elapsed : ℝ≥0) (front back : State) :
    serve elapsed (front ++ back) =
      if front.sum ≤ elapsed then serve (elapsed - front.sum) back
      else serve elapsed front ++ back := by
  induction front generalizing elapsed with
  | nil => simp
  | cons r rest ih =>
    by_cases hr : r ≤ elapsed
    · have hCompare : rest.sum ≤ elapsed - r ↔ r + rest.sum ≤ elapsed := by
        rw [le_tsub_iff_right hr]
        constructor <;> intro h <;> simpa [add_comm] using h
      simp only [List.cons_append, serve, hr, ↓reduceIte, List.sum_cons]
      rw [ih]
      by_cases hs : r + rest.sum ≤ elapsed
      · rw [ite_eq_left hs, ite_eq_left (hCompare.mpr hs)]
        congr 1
        exact tsub_tsub elapsed r rest.sum
      · rw [ite_eq_right hs, ite_eq_right (mt hCompare.mp hs)]
    · have hs : ¬ r + rest.sum ≤ elapsed := by
        intro h
        exact hr ((le_add_of_nonneg_right zero_le).trans h)
      simp [serve, hr, hs]

/-- Until the younger work empties, an older packet and its entire suffix
remain unchanged. This is the deterministic protection needed when
identifying individual LCFS packet lifetimes. -/
theorem serve_append_of_lt (elapsed : ℝ≥0) (front back : State)
    (h : elapsed < front.sum) :
    serve elapsed (front ++ back) = serve elapsed front ++ back := by
  rw [serve_append, ite_eq_right (not_le.mpr h)]

theorem serve_append_of_le (elapsed : ℝ≥0) (front back : State)
    (h : front.sum ≤ elapsed) :
    serve elapsed (front ++ back) = serve (elapsed - front.sum) back := by
  rw [serve_append, ite_eq_left h]

/-- Adding a new arrival preserves an older suffix whenever the service
interval has not exhausted the younger prefix. -/
theorem arrive_append_of_lt (elapsed : ℝ≥0) (front back : State)
    (h : elapsed < front.sum) :
    arrive elapsed (front ++ back) = arrive elapsed front ++ back := by
  simp only [arrive, serve_append_of_lt elapsed front back h, List.cons_append]

/-- The entire evolution above an older suffix is independent of that
suffix until the younger busy period clears. -/
theorem run_append_of_protected (front back : State) (gaps : ℕ → ℝ≥0) (n : ℕ)
    (h : ∀ k < n, gaps k < (run front gaps k).sum) :
    run (front ++ back) gaps n = run front gaps n ++ back := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih (fun k hk => h k (by omega)), arrive_append_of_lt _ _ _ (h n (by omega))]
    rfl

end ButterflyQueues.LCFSResidualStack

namespace ButterflyQueues.LCFSPastReset
open LCFSResidualStack

/-- The two-sided causal stack agrees with its finite forward evolution
from every arrival epoch. -/
theorem stack_run (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) (n : ℕ) :
    stack arrival (i + (n : ℤ)) = run (stack arrival i) (gapsFrom arrival i) n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hi : i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 := by omega
    rw [hi, stack_recursion arrival hMono hStable, ih, run]
    congr 1
    simp [gapsFrom]

end ButterflyQueues.LCFSPastReset

namespace ButterflyQueues.LCFSSourcePaths
open LCFSResidualStack

/-- All arrivals strictly inside a packet's busy block occur before its
younger-work prefix drains. -/
theorem busy_gap_lt_work (arrival : ℤ → ℝ) (hMono : Monotone arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) (k : ℕ) (hk : k + 1 < busyCount arrival i) :
    LCFSPastReset.gapsFrom arrival i k <
      (run [1] (LCFSPastReset.gapsFrom arrival i) k).sum := by
  rw [← NNReal.coe_lt_coe, run_busy_workload arrival hMono i hExists k (by omega)]
  change (Real.toNNReal (arrival (i + (k : ℤ) + 1) - arrival (i + (k : ℤ))) : ℝ) < _
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hMono (by omega)))]
  have h := (busyCount_spec arrival i hExists).2 (k + 1) (by omega) hk
  have hi : i + ((k + 1 : ℕ) : ℤ) = i + (k : ℤ) + 1 := by omega
  rw [hi] at h
  push_cast at h
  linarith

/-- A packet's entire finite busy block evolves independently of every
older residual job, not only when the system starts empty. -/
theorem busy_run_append (arrival : ℤ → ℝ) (hMono : Monotone arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) (back : State) (n : ℕ)
    (hn : n < busyCount arrival i) :
    run (1 :: back) (LCFSPastReset.gapsFrom arrival i) n =
      run [1] (LCFSPastReset.gapsFrom arrival i) n ++ back := by
  apply run_append_of_protected [1] back
  intro k hk
  exact busy_gap_lt_work arrival hMono i hExists k (by omega)

/-- At the proposed departure epoch the packet and all descendants have
drained. Positive older residual jobs are exactly unchanged. -/
theorem busy_clearance_preserves_older (arrival : ℤ → ℝ) (hMono : Monotone arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) (back : State)
    (hPositive : ∀ r ∈ back, 0 < r) :
    serve (Real.toNNReal (departure arrival i -
      arrival (i + ((busyCount arrival i - 1 : ℕ) : ℤ))))
      (run (1 :: back) (LCFSPastReset.gapsFrom arrival i) (busyCount arrival i - 1)) = back := by
  have hPos := busyCount_positive arrival i
  rw [busy_run_append arrival hMono i hExists back _ (by omega)]
  have hTime := busy_departure_clearance arrival hMono i hExists
  have hElapsed : Real.toNNReal (departure arrival i -
      arrival (i + ((busyCount arrival i - 1 : ℕ) : ℤ))) =
      (run [1] (LCFSPastReset.gapsFrom arrival i) (busyCount arrival i - 1)).sum := by
    have he : departure arrival i - arrival (i + ((busyCount arrival i - 1 : ℕ) : ℤ)) =
        ((run [1] (LCFSPastReset.gapsFrom arrival i) (busyCount arrival i - 1)).sum : ℝ) := by
      linarith
    rw [he, Real.toNNReal_coe]
  rw [hElapsed, serve_append_of_le _ _ _ le_rfl, tsub_self]
  exact LCFSPastReset.serve_zero_of_positive hPositive

/-- In the actual causal two-sided stack, the younger busy block and the
older residual suffix have exactly the same decomposition at every
arrival before this packet's departure. -/
theorem stationary_busy_decomposition (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) (n : ℕ) (hn : n < busyCount arrival i) :
    LCFSPastReset.stack arrival (i + (n : ℤ)) =
      run [1] (LCFSPastReset.gapsFrom arrival i) n ++
        serve (LCFSPastReset.gapsFrom arrival (i - 1) 0) (LCFSPastReset.stack arrival (i - 1)) := by
  rw [LCFSPastReset.stack_run arrival hMono hStable]
  have hStart := LCFSPastReset.stack_recursion arrival hMono hStable (i - 1)
  simp only [sub_add_cancel] at hStart
  rw [hStart]
  exact busy_run_append arrival hMono i hExists _ n hn

/-- The proposed packet departure clears its complete younger block in
the stationary causal process, leaving exactly the older jobs that were
present when the packet arrived. -/
theorem stationary_busy_clearance (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) :
    serve (Real.toNNReal (departure arrival i -
      arrival (i + ((busyCount arrival i - 1 : ℕ) : ℤ))))
      (LCFSPastReset.stack arrival (i + ((busyCount arrival i - 1 : ℕ) : ℤ))) =
      serve (LCFSPastReset.gapsFrom arrival (i - 1) 0) (LCFSPastReset.stack arrival (i - 1)) := by
  rw [LCFSPastReset.stack_run arrival hMono hStable]
  have hStart := LCFSPastReset.stack_recursion arrival hMono hStable (i - 1)
  simp only [sub_add_cancel] at hStart
  rw [hStart]
  exact busy_clearance_preserves_older arrival hMono i hExists _
    (LCFSPastReset.serve_positive (LCFSPastReset.stack_positive arrival (i - 1)) _)

end ButterflyQueues.LCFSSourcePaths
