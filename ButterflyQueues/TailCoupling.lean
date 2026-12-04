module
public import ButterflyQueues.Merge
public import ButterflyQueues.FifoInitialState
public import ButterflyQueues.BilateralSelection
public import ButterflyQueues.StationaryRouting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.TailCoupling

def drop {T : Type*} (a : ℕ → T) (k : ℕ) : ℕ → T := fun n => a (n + k)

theorem drop_tail (a : ℕ → ℝ) (k : ℕ) :
    drop (arrivalTail a) k = drop a (k + 1) := by
  funext n
  simp only [drop, arrivalTail_apply, Nat.add_assoc]

/-- Two event streams differ only in finite prefixes. The offsets need not
agree: initial packets can change the number of earlier events. -/
def Equivalent {T : Type*} (a b : ℕ → T) : Prop :=
  ∃ i j, drop a i = drop b j

theorem equivalent_refl {T : Type*} (a : ℕ → T) : Equivalent a a := ⟨0, 0, rfl⟩

theorem equivalent_symm {T : Type*} {a b : ℕ → T} (h : Equivalent a b) :
    Equivalent b a := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

theorem merge_cut (a b : ℕ → ℝ) (ha : Monotone a) (hb : Monotone b)
    (i j : ℕ) (t : ℝ) (hai : ∀ k < i, a k < t) (hbi : ∀ k < j, b k < t)
    (hat : t ≤ a i) (hbt : t ≤ b j) (n : ℕ) :
    mergeArrivals a b (n + (i + j)) = mergeArrivals (drop a i) (drop b j) n := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hHead : ¬a 0 ≤ b 0 := not_le.mpr ((hbi 0 (by omega)).trans_le hat)
      have hStep := mergeArrivals_step a b ha hb (n + j)
      rw [ite_eq_right hHead] at hStep
      have hRec := merge_cut a (arrivalTail b) ha
        (by intro x y h; simpa only [arrivalTail_apply] using hb (Nat.add_le_add_right h 1)) 0 j t
        (by intro k hk; omega) (by intro k hk; simpa only [arrivalTail_apply] using hbi (k + 1) (by omega)) hat (by simpa only [arrivalTail_apply] using hbt) n
      simp only [Nat.zero_add] at hRec
      rw [drop_tail] at hRec
      simpa [drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hStep.trans (show _ = _ from hRec)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    by_cases hHead : a 0 ≤ b 0
    · have hStep := mergeArrivals_step_left a b ha hb hHead (n + (i + j))
      have hRec := merge_cut (arrivalTail a) b
        (by intro x y h; simpa only [arrivalTail_apply] using ha (Nat.add_le_add_right h 1)) hb i j t
        (by intro k hk; simpa only [arrivalTail_apply] using hai (k + 1) (by omega)) hbi (by simpa only [arrivalTail_apply] using hat) hbt n
      rw [drop_tail] at hRec
      simpa [drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hStep.trans (show _ = _ from hRec)
    · have hj : j ≠ 0 := by
        intro hj
        subst j
        exact hHead (le_of_lt ((hai 0 (by omega)).trans_le hbt))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have hStep := mergeArrivals_step a b ha hb (n + (i + 1 + j))
      rw [ite_eq_right hHead] at hStep
      have hRec := merge_cut a (arrivalTail b) ha
        (by intro x y h; simpa only [arrivalTail_apply] using hb (Nat.add_le_add_right h 1)) (i + 1) j t
        hai (by intro k hk; simpa only [arrivalTail_apply] using hbi (k + 1) (by omega)) hat (by simpa only [arrivalTail_apply] using hbt) n
      rw [drop_tail] at hRec
      simpa [drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hStep.trans (show _ = _ from hRec)
termination_by i + j

theorem common_cut (a b : ℕ → ℝ) (ha : Monotone a) (hb : Monotone b)
    (i j : ℕ) (h : drop a i = drop b j) (t : ℝ)
    (hai : a i < t) (hbj : b j < t) (hUnbounded : ∃ n, t ≤ a (n + i)) :
    ∃ u v, (∀ k < u, a k < t) ∧ (∀ k < v, b k < t) ∧
      t ≤ a u ∧ t ≤ b v ∧ drop a u = drop b v := by
  let k := Nat.find hUnbounded
  have hk : t ≤ a (k + i) := Nat.find_spec hUnbounded
  have hTail (n : ℕ) : a (n + i) = b (n + j) := congrFun h n
  refine ⟨k + i, k + j, ?_, ?_, hk, ?_, ?_⟩
  · intro r hr
    by_cases hri : r < i
    · exact (ha (by omega : r ≤ i)).trans_lt hai
    · have hSmall : r - i < k := by omega
      have hNot := Nat.find_min hUnbounded hSmall
      have hIndex : r - i + i = r := by omega
      rw [hIndex] at hNot
      exact lt_of_not_ge hNot
  · intro r hr
    by_cases hrj : r < j
    · exact (hb (by omega : r ≤ j)).trans_lt hbj
    · have hSmall : r - j < k := by omega
      have hNot := Nat.find_min hUnbounded hSmall
      rw [hTail] at hNot
      have hIndex : r - j + j = r := by omega
      rw [hIndex] at hNot
      exact lt_of_not_ge hNot
  · rw [← hTail]
    exact hk
  · funext n
    exact (show a (n + (k + i)) = b (n + (k + j)) by
      simpa only [Nat.add_assoc] using hTail (n + k))

/-- Chronological merging preserves agreement after finite prefixes, even
when the two coupled systems have different numbers of earlier arrivals. -/
theorem merge_equivalent (a b c d : ℕ → ℝ)
    (ha : Monotone a) (hb : Monotone b) (hc : Monotone c) (hd : Monotone d)
    (hac : Equivalent a c) (hbd : Equivalent b d)
    (hua : ∀ t : ℝ, ∃ n, t ≤ a n) (hub : ∀ t : ℝ, ∃ n, t ≤ b n) :
    Equivalent (mergeArrivals a b) (mergeArrivals c d) := by
  obtain ⟨i, j, hij⟩ := hac
  obtain ⟨k, l, hkl⟩ := hbd
  let t := max (max (a i) (c j)) (max (b k) (d l)) + 1
  have hai : a i < t := by dsimp [t]; linarith [le_max_left (a i) (c j), le_max_left (max (a i) (c j)) (max (b k) (d l))]
  have hcj : c j < t := by dsimp [t]; linarith [le_max_right (a i) (c j), le_max_left (max (a i) (c j)) (max (b k) (d l))]
  have hbk : b k < t := by dsimp [t]; linarith [le_max_left (b k) (d l), le_max_right (max (a i) (c j)) (max (b k) (d l))]
  have hdl : d l < t := by dsimp [t]; linarith [le_max_right (b k) (d l), le_max_right (max (a i) (c j)) (max (b k) (d l))]
  obtain ⟨u, v, hau, hcv, hat, hct, hEqA⟩ := common_cut a c ha hc i j hij t hai hcj (by
    obtain ⟨n, hn⟩ := hua t
    exact ⟨n, hn.trans (ha (Nat.le_add_right n i))⟩)
  obtain ⟨w, x, hbw, hdx, hbt, hdt, hEqB⟩ := common_cut b d hb hd k l hkl t hbk hdl (by
    obtain ⟨n, hn⟩ := hub t
    exact ⟨n, hn.trans (hb (Nat.le_add_right n k))⟩)
  refine ⟨u + w, v + x, ?_⟩
  funext n
  dsimp only [drop]
  rw [merge_cut a b ha hb u w t hau hbw hat hbt,
    merge_cut c d hc hd v x t hcv hdx hct hdt, hEqA, hEqB]

theorem nth_drop (predicate : ℕ → Prop) [DecidablePred predicate] (i : ℕ)
    (hInfinite : (Set.ofPred (fun n => predicate (n + i))).Infinite) (n : ℕ) :
    Nat.nth predicate (n + Nat.count predicate i) =
      Nat.nth (fun k => predicate (k + i)) n + i := by
  have hMem := Nat.nth_mem_of_infinite hInfinite n
  have hCount : Nat.count predicate
      (Nat.nth (fun k => predicate (k + i)) n + i) = n + Nat.count predicate i := by
    rw [Nat.count_add', Nat.count_nth_of_infinite hInfinite]
  rw [← hCount]
  exact Nat.nth_count hMem

/-- Apply a mark to each local arrival. Agreement of arrival times and marks
after their respective prefixes gives agreement of each port's selected tail. -/
theorem selected_tails (a b : ℕ → ℝ) (m r : ℕ → Bool) (i j : ℕ)
    (hArrival : drop a i = drop b j) (hMarks : drop m i = drop r j)
    (port : Bool) (hInfinite : (Set.ofPred (fun n => m (n + i) = port)).Infinite) :
    drop (fun n => a (Nat.nth (fun k => m k = port) n))
        (Nat.count (fun k => m k = port) i) =
      drop (fun n => b (Nat.nth (fun k => r k = port) n))
        (Nat.count (fun k => r k = port) j) := by
  have hPred : (fun n => m (n + i) = port) = (fun n => r (n + j) = port) := by
    funext n
    rw [show m (n + i) = r (n + j) from congrFun hMarks n]
  have hOther : (Set.ofPred (fun n => r (n + j) = port)).Infinite := by
    rw [← hPred]
    exact hInfinite
  funext n
  dsimp only [drop]
  rw [nth_drop _ i hInfinite, nth_drop _ j hOther, ← hPred]
  exact congrFun hArrival _

theorem fifo_equivalent (a b : ℕ → ℝ) (first second mean : ℝ)
    (h : Equivalent a b) (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    Equivalent (FifoInitialState.departure a first) (FifoInitialState.departure b second) := by
  obtain ⟨i, j, h⟩ := h
  have hEq := FifoInitialState.eventually_departure_eq_of_equal_tails a b first second i j
    (congrFun h) mean hLoad (BilateralRates.average_add a mean hMean i)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hEq
  refine ⟨k + i, k + j, ?_⟩
  funext n
  simpa only [drop, ← Nat.add_assoc] using hk (n + k) (Nat.le_add_left k n)

/-- Fresh bilateral marks allow either sign of the finite relabeling. -/
theorem shifted_marks_align (marks : ℤ → Bool) (i j : ℕ) :
    drop (fun n : ℕ => marks (n : ℤ)) i =
      drop (fun n : ℕ => marks ((n : ℤ) + (i : ℤ) - (j : ℤ))) j := by
  funext n
  dsimp [drop]
  congr 1
  omega

/-- Relabeling fresh routing marks by an upstream-measurable offset preserves
their entire joint product law, including independence from upstream traffic. -/
theorem routing_coupling_preserving {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] (p : unitInterval)
    (left right : Ω → ι → ℕ)
    (hLeft : ∀ a, Measurable (fun ω => left ω a))
    (hRight : ∀ a, Measurable (fun ω => right ω a)) :
    MeasurePreserving
      (fun pair : Ω × (ι → ℤ → Bool) =>
        (pair.1, StationaryRouting.shiftFamily pair.2
          (fun a => (left pair.1 a : ℤ) - (right pair.1 a : ℤ))))
      (μ.prod (QueueInput.routingInputLaw ι p))
      (μ.prod (QueueInput.routingInputLaw ι p)) := by
  exact StationaryRouting.skew_preserving p id (MeasurePreserving.id μ)
    (fun ω a => (left ω a : ℤ) - (right ω a : ℤ))
    (fun a => ((measurable_of_countable _ : Measurable (fun n : ℕ => (n : ℤ))).comp (hLeft a)).sub
      ((measurable_of_countable _ : Measurable (fun n : ℕ => (n : ℤ))).comp (hRight a)))

/-- The alignment offsets can be chosen measurably from the upstream streams.
No fresh routing marks enter this choice. -/
theorem exists_measurable_alignment {Ω : Type*} [MeasurableSpace Ω]
    (a b : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n))
    (hb : ∀ n, Measurable (fun ω => b ω n)) (h : ∀ ω, Equivalent (a ω) (b ω)) :
    ∃ i j : Ω → ℕ, Measurable i ∧ Measurable j ∧
      ∀ ω, drop (a ω) (i ω) = drop (b ω) (j ω) := by
  classical
  let pred : Ω → ℕ → Prop := fun ω k =>
    drop (a ω) (Nat.unpair k).1 = drop (b ω) (Nat.unpair k).2
  have hExists (ω : Ω) : ∃ k, pred ω k := by
    obtain ⟨i, j, hij⟩ := h ω
    exact ⟨Nat.pair i j, by simpa only [pred, Nat.unpair_pair] using hij⟩
  have hPred (k : ℕ) : MeasurableSet {ω | pred ω k} := by
    have hSet : {ω | pred ω k} =
        ⋂ n : ℕ, {ω | a ω (n + (Nat.unpair k).1) = b ω (n + (Nat.unpair k).2)} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, pred, drop, funext_iff]
    rw [hSet]
    exact MeasurableSet.iInter (fun n => measurableSet_eq_fun (ha _) (hb _))
  have hFind := measurable_find hExists hPred
  refine ⟨fun ω => (Nat.unpair (Nat.find (hExists ω))).1,
    fun ω => (Nat.unpair (Nat.find (hExists ω))).2,
    (measurable_of_countable (fun k => (Nat.unpair k).1)).comp hFind,
    (measurable_of_countable (fun k => (Nat.unpair k).2)).comp hFind, ?_⟩
  intro ω
  exact Nat.find_spec (hExists ω)

theorem density_drop (marks : ℕ → Bool) (port : Bool) (q : ℝ) (i : ℕ)
    (h : Tendsto (fun n => (Nat.count (fun k => marks k = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 q)) :
    Tendsto (fun n => (Nat.count (fun k => marks (k + i) = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 q) := by
  have hShift := BilateralRates.average_add
    (fun n => (Nat.count (fun k => marks k = port) n : ℝ)) q h i
  have hZero : Tendsto (fun n : ℕ =>
      (Nat.count (fun k => marks k = port) i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hResult := hShift.sub hZero
  simp only [sub_zero] at hResult
  apply hResult.congr'
  filter_upwards [] with n
  rw [Nat.count_add', Nat.cast_add, add_div]
  ring

theorem switch_equivalent (a b : ℕ → ℝ) (m r : ℕ → Bool) (i j : ℕ)
    (hArrival : drop a i = drop b j) (hMarks : drop m i = drop r j)
    (port : Bool) (first second mean q : ℝ) (hq : 0 < q) (hLoad : q < mean)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean))
    (hDensity : Tendsto (fun n => (Nat.count (fun k => m k = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 q)) :
    Equivalent
      (FifoInitialState.departure (fun n => a (Nat.nth (fun k => m k = port) n)) first)
      (FifoInitialState.departure (fun n => b (Nat.nth (fun k => r k = port) n)) second) := by
  have hInfinite := routing_infinite_of_density _ q hq (density_drop m port q i hDensity)
  apply fifo_equivalent _ _ first second (mean * q⁻¹)
    ⟨Nat.count (fun k => m k = port) i, Nat.count (fun k => r k = port) j,
      selected_tails a b m r i j hArrival hMarks port hInfinite⟩
  · have hDiv := (lt_div_iff₀ hq).mpr (show 1 * q < mean by simpa using hLoad)
    simpa only [div_eq_mul_inv] using hDiv
  · exact selectedArrival_average a _ mean q hq hMean hDensity

/-- A total, canonical alignment; zero is used if the streams have no common
tail. This makes the random relabeling defined even off its probability-one set. -/
noncomputable def alignment (a b : ℕ → ℝ) : ℕ × ℕ :=
  Nat.unpair (Nat.nth (fun k => drop a (Nat.unpair k).1 = drop b (Nat.unpair k).2) 0)

theorem alignment_spec (a b : ℕ → ℝ) (h : Equivalent a b) :
    drop a (alignment a b).1 = drop b (alignment a b).2 := by
  classical
  have he : ∃ k : ℕ, drop a (Nat.unpair k).1 = drop b (Nat.unpair k).2 := by
    obtain ⟨i, j, hij⟩ := h
    exact ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using hij⟩
  dsimp only [alignment]
  rw [Nat.nth_zero_of_exists he]
  exact Nat.find_spec he

theorem measurable_alignment {Ω : Type*} [MeasurableSpace Ω]
    (a b : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n))
    (hb : ∀ n, Measurable (fun ω => b ω n)) :
    Measurable (fun ω => alignment (a ω) (b ω)) := by
  have hPred (k : ℕ) : MeasurableSet
      {ω | drop (a ω) (Nat.unpair k).1 = drop (b ω) (Nat.unpair k).2} := by
    have hSet : {ω | drop (a ω) (Nat.unpair k).1 = drop (b ω) (Nat.unpair k).2} =
        ⋂ n : ℕ, {ω | a ω (n + (Nat.unpair k).1) = b ω (n + (Nat.unpair k).2)} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, drop, funext_iff]
    rw [hSet]
    exact MeasurableSet.iInter (fun n => measurableSet_eq_fun (ha _) (hb _))
  exact (measurable_of_countable Nat.unpair).comp
    (BilateralSelection.measurable_nth _ hPred 0)

noncomputable def coupledMarks (a b : ℕ → ℝ) (marks : ℤ → Bool) : ℕ → Bool :=
  fun n => marks ((n : ℤ) + ((alignment a b).1 : ℤ) - ((alignment a b).2 : ℤ))

theorem coupledMarks_align (a b : ℕ → ℝ) (marks : ℤ → Bool) :
    drop (fun n : ℕ => marks (n : ℤ)) (alignment a b).1 =
      drop (coupledMarks a b marks) (alignment a b).2 :=
  shifted_marks_align marks _ _

theorem aligned_routing_preserving {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] (p : unitInterval)
    (a b : Ω → ι → ℕ → ℝ)
    (ha : ∀ v n, Measurable (fun ω => a ω v n))
    (hb : ∀ v n, Measurable (fun ω => b ω v n)) :
    MeasurePreserving
      (fun pair : Ω × (ι → ℤ → Bool) =>
        (pair.1, StationaryRouting.shiftFamily pair.2 (fun v =>
          ((alignment (a pair.1 v) (b pair.1 v)).1 : ℤ) -
            ((alignment (a pair.1 v) (b pair.1 v)).2 : ℤ))))
      (μ.prod (QueueInput.routingInputLaw ι p))
      (μ.prod (QueueInput.routingInputLaw ι p)) := by
  exact routing_coupling_preserving p _ _
    (fun v => (measurable_alignment _ _ (ha v) (hb v)).fst)
    (fun v => (measurable_alignment _ _ (ha v) (hb v)).snd)

end ButterflyQueues.TailCoupling
