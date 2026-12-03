module
public import ButterflyQueues.BackwardWorkloadRate
public import ButterflyQueues.BilateralSelection
public import ButterflyQueues.BilateralRates
public import ButterflyQueues.PoissonInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory
open scoped Topology NNReal

namespace ButterflyQueues.RoutedFifo

def work (marks : ℤ → Bool) (port : Bool) : ℤ → ℝ :=
  fun i => QueueInput.routedWork port (marks i)

def increment (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) (i : ℤ) : ℝ :=
  work marks port i - (arrival (i + 1) - arrival i)

noncomputable def waiting (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) (i : ℤ) : ℝ :=
  Loynes.backwardWorkload (increment arrival marks port) i

noncomputable def departure (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) (i : ℤ) : ℝ :=
  arrival i + waiting arrival marks port i + 1

def Stable (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) : Prop :=
  ∀ i : ℤ, Tendsto (Loynes.pastSum (increment arrival marks port) i) atTop atBot

theorem pastSum_eq (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) (i : ℤ) (n : ℕ) :
    Loynes.pastSum (increment arrival marks port) i n =
      Loynes.pastSum (work marks port) i n + arrival (i - (n : ℤ)) - arrival i := by
  induction n with
  | zero => simp [Loynes.pastSum]
  | succ n ih =>
    simp only [Loynes.pastSum, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    unfold increment
    rw [show i - 1 - (n : ℤ) + 1 = i - (n : ℤ) by omega,
      show i - 1 - (n : ℤ) = i - ((n + 1 : ℕ) : ℤ) by omega]
    ring

theorem netInput_average (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (mean frequency : ℝ)
    (hArrival : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)))
    (hWork : ∀ i : ℤ, Tendsto (fun n : ℕ => Loynes.pastSum (work marks port) i n / (n : ℝ))
      atTop (𝓝 frequency)) (i : ℤ) :
    Tendsto (fun n : ℕ => Loynes.pastSum (increment arrival marks port) i n / (n : ℝ))
      atTop (𝓝 (frequency - mean)) := by
  have hZero : Tendsto (fun n : ℕ => arrival i / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((hWork i).add (hArrival i)).sub hZero
  simp only [sub_zero, ← sub_eq_add_neg] at h
  apply h.congr'
  exact Eventually.of_forall (fun n => by
    change Loynes.pastSum (work marks port) i n / (n : ℝ) +
      arrival (i - (n : ℤ)) / (n : ℝ) - arrival i / (n : ℝ) =
        Loynes.pastSum (increment arrival marks port) i n / (n : ℝ)
    rw [pastSum_eq, sub_div, add_div])

theorem stable_of_average (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (mean frequency : ℝ) (hLoad : frequency < mean)
    (hArrival : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)))
    (hWork : ∀ i : ℤ, Tendsto (fun n : ℕ => Loynes.pastSum (work marks port) i n / (n : ℝ))
      atTop (𝓝 frequency)) : Stable arrival marks port := by
  intro i
  exact Loynes.drift_of_negative_average _ _ (sub_neg.mpr hLoad)
    (netInput_average arrival marks port mean frequency hArrival hWork i)

theorem waiting_nonneg (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hStable : Stable arrival marks port) (i : ℤ) : 0 ≤ waiting arrival marks port i :=
  Loynes.backwardWorkload_nonneg _ i (Loynes.pastSum_bounded _ i (hStable i))

theorem start_recursion (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hStable : Stable arrival marks port) (i : ℤ) :
    arrival (i + 1) + waiting arrival marks port (i + 1) =
      max (arrival (i + 1)) (arrival i + waiting arrival marks port i + work marks port i) := by
  unfold waiting
  rw [Loynes.backwardWorkload_recursion _ _
    (Loynes.pastSum_bounded _ i (hStable i))
    (Loynes.pastSum_bounded _ (i + 1) (hStable (i + 1))), add_max, add_zero]
  congr 1
  unfold increment
  ring

theorem start_monotone (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hStable : Stable arrival marks port) :
    Monotone (fun i => arrival i + waiting arrival marks port i) := by
  apply monotone_int_of_le_succ
  intro i
  rw [start_recursion arrival marks port hStable i]
  have hWork : 0 ≤ work marks port i := by unfold work QueueInput.routedWork; split_ifs <;> norm_num
  exact (le_add_of_nonneg_right hWork).trans (le_max_right _ _)

theorem departure_monotone (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hStable : Stable arrival marks port) : Monotone (departure arrival marks port) :=
  (start_monotone arrival marks port hStable).add_const 1

theorem selected_gap (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hStable : Stable arrival marks port) {i j : ℤ} (hij : i < j) (hMark : marks i = port) :
    departure arrival marks port i + 1 ≤ departure arrival marks port j := by
  have hStep := le_max_right (arrival (i + 1))
    (arrival i + waiting arrival marks port i + work marks port i)
  rw [← start_recursion arrival marks port hStable i] at hStep
  have hMono := start_monotone arrival marks port hStable (show i + 1 ≤ j by omega)
  have hWork : work marks port i = 1 := by simp [work, QueueInput.routedWork, hMark]
  rw [hWork] at hStep
  unfold departure
  linarith

theorem departure_past_average (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (mean frequency : ℝ) (hLoad : frequency < mean)
    (hArrival : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)))
    (hWork : ∀ i : ℤ, Tendsto (fun n : ℕ => Loynes.pastSum (work marks port) i n / (n : ℝ))
      atTop (𝓝 frequency)) (i : ℤ) :
    Tendsto (fun n : ℕ => departure arrival marks port (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)) := by
  have hStable := stable_of_average arrival marks port mean frequency hLoad hArrival hWork
  have hWaiting := Loynes.backwardWorkload_past_average _ i (frequency - mean)
    (sub_neg.mpr hLoad)
    (netInput_average arrival marks port mean frequency hArrival hWork i) hStable
  have hZero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((hArrival i).add hWaiting).add hZero
  simp only [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun n => by simp only [departure, add_div]; rfl)

noncomputable def selectedDeparture (arrival : ℤ → ℝ) (marks : ℤ → Bool)
    (port : Bool) (i : ℤ) : ℝ :=
  departure arrival marks port (BilateralSelection.index marks port i)

theorem selectedDeparture_past_average (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (mean frequency : ℝ) (hPositive : 0 < frequency) (hLoad : frequency < mean)
    (hArrival : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)))
    (hWork : ∀ i : ℤ, Tendsto (fun n : ℕ => Loynes.pastSum (work marks port) i n / (n : ℝ))
      atTop (𝓝 frequency))
    (hRec : BilateralSelection.Recurs marks port)
    (hDensity : Tendsto (fun n => (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℝ) /
      (n : ℝ)) atTop (𝓝 frequency)) (i : ℤ) :
    Tendsto (fun n : ℕ => selectedDeparture arrival marks port (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-(mean * frequency⁻¹))) := by
  have hStable := stable_of_average arrival marks port mean frequency hLoad hArrival hWork
  have hMono := (departure_monotone arrival marks port hStable).comp
    (BilateralSelection.index_strictMono marks port hRec).monotone
  apply BilateralRates.past_average _ hMono _ _ i
  have hPast := departure_past_average arrival marks port mean frequency hLoad hArrival hWork (-1)
  have hSelect := selectedArrival_average (fun n : ℕ => departure arrival marks port (-1 - (n : ℤ)))
    (fun k => marks (-1 - (k : ℤ)) = port) (-mean) frequency hPositive hPast hDensity
  change Tendsto (fun n : ℕ => departure arrival marks port
    (BilateralSelection.index marks port (-1 - (n : ℤ))) / (n : ℝ)) _ _
  simpa only [BilateralSelection.index_negSucc, neg_mul] using hSelect

noncomputable def departureStream (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (mean frequency : ℝ) (hPositive : 0 < frequency) (hLoad : frequency < mean)
    (hArrival : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)))
    (hWork : ∀ i : ℤ, Tendsto (fun n : ℕ => Loynes.pastSum (work marks port) i n / (n : ℝ))
      atTop (𝓝 frequency))
    (hRec : BilateralSelection.Recurs marks port)
    (hDensity : Tendsto (fun n => (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℝ) /
      (n : ℝ)) atTop (𝓝 frequency))
    (hFuture : Tendsto (fun n : ℕ => arrival (n : ℤ)) atTop atTop) :
    TwoSidedMerge.Stream := by
  have hStable := stable_of_average arrival marks port mean frequency hLoad hArrival hWork
  apply TwoSidedMerge.ofStableArrivals (selectedDeparture arrival marks port)
  · exact (departure_monotone arrival marks port hStable).comp
      (BilateralSelection.index_strictMono marks port hRec).monotone
  · apply TwoSidedFifo.backwardStable_of_average _ (mean * frequency⁻¹)
    · exact (lt_mul_inv_iff₀ hPositive).mpr (by simpa only [one_mul] using hLoad)
    · exact selectedDeparture_past_average arrival marks port mean frequency
        hPositive hLoad hArrival hWork hRec hDensity
  · have hNth := (Nat.nth_strictMono hRec.1).tendsto_atTop
    have hLimit := hFuture.comp hNth
    apply tendsto_atTop.mpr
    intro bound
    filter_upwards [(tendsto_atTop.mp hLimit) bound] with n hn
    change bound ≤ departure arrival marks port (BilateralSelection.index marks port (n : ℤ))
    rw [BilateralSelection.index_nat]
    have hW := waiting_nonneg arrival marks port hStable
      (Nat.nth (fun k => marks (k : ℤ) = port) n)
    change bound ≤ arrival (Nat.nth (fun k => marks (k : ℤ) = port) n : ℤ) at hn
    unfold departure
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_selectedDeparture (arrival : Ω → ℤ → ℝ) (marks : Ω → ℤ → Bool)
    (hArrival : ∀ i, Measurable (fun ω => arrival ω i))
    (hMarks : ∀ i, Measurable (fun ω => marks ω i)) (port : Bool) (i : ℤ) :
    Measurable (fun ω => selectedDeparture (arrival ω) (marks ω) port i) := by
  have hDep (j : ℤ) : Measurable (fun ω => departure (arrival ω) (marks ω) port j) := by
    apply Measurable.add _ measurable_const
    apply Measurable.add (hArrival j)
    apply Loynes.measurable_backwardWorkload
    intro k
    exact ((measurable_of_countable (QueueInput.routedWork port)).comp (hMarks k)).sub
      ((hArrival (k + 1)).sub (hArrival k))
  have hEval : Measurable (fun pair : ℤ × Ω =>
      departure (arrival pair.2) (marks pair.2) port pair.1) :=
    measurable_from_prod_countable_right hDep
  have hPair : Measurable (fun ω => (BilateralSelection.index (marks ω) port i, ω)) :=
    (BilateralSelection.measurable_index marks hMarks port i).prodMk measurable_id
  have h := hEval.comp hPair
  have hFunction : ((fun pair : ℤ × Ω => departure (arrival pair.2) (marks pair.2) port pair.1) ∘
      (fun ω => (BilateralSelection.index (marks ω) port i, ω))) =
      (fun ω => selectedDeparture (arrival ω) (marks ω) port i) := by funext ω; rfl
  rw [hFunction] at h
  exact h

end ButterflyQueues.RoutedFifo
