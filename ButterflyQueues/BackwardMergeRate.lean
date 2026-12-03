module
public import ButterflyQueues.MeasurableMerge
public import ButterflyQueues.BilateralRates
public import ButterflyQueues.MergeRate

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory
open scoped Topology

namespace ButterflyQueues.TwoSidedMerge

theorem ofLabel_port_strictMono (left right : Stream) (port : Bool) :
    StrictMono (fun i => ofLabel left right (port, i)) := by
  intro i j hij
  have hTime : eventTime left right (port, i) ≤ eventTime left right (port, j) := by
    cases port <;> first | exact left.ordered hij.le | exact right.ordered hij.le
  change toLex (eventTime left right (port, i), toLex (port, i)) <
    toLex (eventTime left right (port, j), toLex (port, j))
  rcases lt_or_eq_of_le hTime with h | h
  · exact Prod.Lex.lt_iff.mpr (Or.inl h)
  · apply Prod.Lex.lt_iff.mpr
    exact Or.inr ⟨h, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hij⟩)⟩

theorem rank_eq_pointed (left right : Stream) (label : Bool × ℤ) :
    rank left right label = (pointedEnumeration left right).symm (ofLabel left right label) := by
  rw [rank_eq]
  simp [pointedEnumeration, OrderIso.addRight, sub_eq_add_neg]

theorem intervalLabels_card_rank (left right : Stream) (a b : Bool × ℤ) :
    (intervalLabels left right a b).ncard = (rank left right b - rank left right a).toNat := by
  rw [intervalLabels_ncard, rank_eq, rank_eq]
  congr 1
  omega

theorem ncard_portIntervals (a b c d : ℤ) :
    (((fun i : ℤ => (false, i)) '' Set.Ioc a b) ∪
      ((fun i : ℤ => (true, i)) '' Set.Ioc c d)).ncard =
      (b - a).toNat + (d - c).toNat := by
  have hDisjoint : Disjoint ((fun i : ℤ => (false, i)) '' Set.Ioc a b)
      ((fun i : ℤ => (true, i)) '' Set.Ioc c d) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨i, _, rfl⟩ ⟨j, _, h⟩
    cases h
  rw [Set.ncard_union_eq hDisjoint (Set.finite_Ioc _ _ |>.image _)
    (Set.finite_Ioc _ _ |>.image _), Set.ncard_image_of_injective _ (by
      intro i j h; exact (Prod.mk.inj h).2), Set.ncard_image_of_injective _ (by
      intro i j h; exact (Prod.mk.inj h).2), ← Finset.coe_Ioc, ← Finset.coe_Ioc,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Int.card_Ioc, Int.card_Ioc]

theorem merge_past_lower (left right : Stream) (b : ℤ)
    (hB : ofLabel left right (true, b) ≤ ofLabel left right (false, 0)) (I J : ℕ) :
    min (left.time (-(I : ℤ))) (right.time (b - (J : ℤ))) ≤
      (pointedMerge left right).time (-((I + J : ℕ) : ℤ)) := by
  let l : Bool × ℤ := (false, -(I : ℤ))
  let r : Bool × ℤ := (true, b - (J : ℤ))
  let bottom := if ofLabel left right l ≤ ofLabel left right r then l else r
  have hBottom : ofLabel left right bottom = min (ofLabel left right l) (ofLabel left right r) := by
    unfold bottom
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hTopL : ofLabel left right l ≤ ofLabel left right (false, 0) :=
    (ofLabel_port_strictMono left right false).monotone (show -(I : ℤ) ≤ 0 by omega)
  have hTopR : ofLabel left right r ≤ ofLabel left right (false, 0) :=
    ((ofLabel_port_strictMono left right true).monotone
      (show b - (J : ℤ) ≤ b by omega)).trans hB
  have hTop : ofLabel left right bottom ≤ ofLabel left right (false, 0) := by
    rw [hBottom]
    exact (min_le_left _ _).trans hTopL
  have hSubset : (((fun i : ℤ => (false, i)) '' Set.Ioc (-(I : ℤ)) 0) ∪
      ((fun i : ℤ => (true, i)) '' Set.Ioc (b - (J : ℤ)) b)) ⊆
      intervalLabels left right bottom (false, 0) := by
    rintro label (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · constructor
      · rw [hBottom]
        exact (min_le_left _ _).trans_lt ((ofLabel_port_strictMono left right false) hj.1)
      · exact (ofLabel_port_strictMono left right false).monotone hj.2
    · constructor
      · rw [hBottom]
        exact (min_le_right _ _).trans_lt ((ofLabel_port_strictMono left right true) hj.1)
      · exact ((ofLabel_port_strictMono left right true).monotone hj.2).trans hB
  have hFinite : (intervalLabels left right bottom (false, 0)).Finite := by
    rw [intervalLabels_eq_image]
    exact (Set.finite_Ioc _ _).image _
  have hCard := Set.ncard_le_ncard hSubset hFinite
  rw [ncard_portIntervals, intervalLabels_card_rank] at hCard
  have hRank : rank left right (false, 0) = 0 := by simp [rank]
  rw [hRank] at hCard
  have hOrder : rank left right bottom ≤ 0 := by
    rw [rank_eq_pointed]
    have h := (pointedEnumeration left right).symm.monotone hTop
    have hZero : (pointedEnumeration left right).symm (ofLabel left right (false, 0)) = 0 := by
      rw [← pointedEnumeration_zero, OrderIso.symm_apply_apply]
    rw [hZero] at h
    exact h
  have hIndex : rank left right bottom ≤ -((I + J : ℕ) : ℤ) := by omega
  have hEvents := (pointedEnumeration left right).monotone hIndex
  rw [rank_eq_pointed, OrderIso.apply_symm_apply] at hEvents
  have hTimes := time_monotone left right hEvents
  change time (ofLabel left right bottom) ≤ _ at hTimes
  rw [hBottom] at hTimes
  have hMin : time (min (ofLabel left right l) (ofLabel left right r)) =
      min (left.time (-(I : ℤ))) (right.time (b - (J : ℤ))) := by
    exact (time_monotone left right).map_min
  rw [hMin] at hTimes
  exact hTimes

theorem merge_past_upper (left right : Stream) (b t : ℤ)
    (hB : ofLabel left right (true, b) ≤ ofLabel left right (false, 0))
    (hT : ofLabel left right (false, 0) ≤ ofLabel left right (true, t)) (I J : ℕ) :
    (pointedMerge left right).time (-((I + J + (t - b).toNat : ℕ) : ℤ)) ≤
      max (left.time (-(I : ℤ))) (right.time (b - (J : ℤ))) := by
  let l : Bool × ℤ := (false, -(I : ℤ))
  let r : Bool × ℤ := (true, b - (J : ℤ))
  let bottom := if ofLabel left right l ≤ ofLabel left right r then r else l
  have hBottom : ofLabel left right bottom = max (ofLabel left right l) (ofLabel left right r) := by
    unfold bottom
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  have hTopL : ofLabel left right l ≤ ofLabel left right (false, 0) :=
    (ofLabel_port_strictMono left right false).monotone (show -(I : ℤ) ≤ 0 by omega)
  have hTopR : ofLabel left right r ≤ ofLabel left right (false, 0) :=
    ((ofLabel_port_strictMono left right true).monotone
      (show b - (J : ℤ) ≤ b by omega)).trans hB
  have hTop : ofLabel left right bottom ≤ ofLabel left right (false, 0) := by
    rw [hBottom]
    exact max_le hTopL hTopR
  have hBT : b ≤ t := (ofLabel_port_strictMono left right true).le_iff_le.mp (hB.trans hT)
  have hSubset : intervalLabels left right bottom (false, 0) ⊆
      (((fun i : ℤ => (false, i)) '' Set.Ioc (-(I : ℤ)) 0) ∪
      ((fun i : ℤ => (true, i)) '' Set.Ioc (b - (J : ℤ)) t)) := by
    rintro ⟨port, j⟩ hj
    change ofLabel left right bottom < ofLabel left right (port, j) ∧
      ofLabel left right (port, j) ≤ ofLabel left right (false, 0) at hj
    rw [hBottom] at hj
    cases port with
    | false =>
      exact Or.inl ⟨j, ⟨(ofLabel_port_strictMono left right false).lt_iff_lt.mp
        ((le_max_left _ _).trans_lt hj.1),
          (ofLabel_port_strictMono left right false).le_iff_le.mp hj.2⟩, rfl⟩
    | true =>
      exact Or.inr ⟨j, ⟨(ofLabel_port_strictMono left right true).lt_iff_lt.mp
        ((le_max_right _ _).trans_lt hj.1),
          (ofLabel_port_strictMono left right true).le_iff_le.mp (hj.2.trans hT)⟩, rfl⟩
  have hFinite : ((((fun i : ℤ => (false, i)) '' Set.Ioc (-(I : ℤ)) 0) ∪
      ((fun i : ℤ => (true, i)) '' Set.Ioc (b - (J : ℤ)) t))).Finite :=
    ((Set.finite_Ioc _ _).image _).union ((Set.finite_Ioc _ _).image _)
  have hCard := Set.ncard_le_ncard hSubset hFinite
  rw [ncard_portIntervals, intervalLabels_card_rank] at hCard
  have hRank : rank left right (false, 0) = 0 := by simp [rank]
  rw [hRank] at hCard
  have hOrder : rank left right bottom ≤ 0 := by
    rw [rank_eq_pointed]
    have h := (pointedEnumeration left right).symm.monotone hTop
    have hZero : (pointedEnumeration left right).symm (ofLabel left right (false, 0)) = 0 := by
      rw [← pointedEnumeration_zero, OrderIso.symm_apply_apply]
    rw [hZero] at h
    exact h
  have hIndex : -((I + J + (t - b).toNat : ℕ) : ℤ) ≤ rank left right bottom := by omega
  have hEvents := (pointedEnumeration left right).monotone hIndex
  rw [rank_eq_pointed, OrderIso.apply_symm_apply] at hEvents
  have hTimes := time_monotone left right hEvents
  change _ ≤ time (ofLabel left right bottom) at hTimes
  rw [hBottom] at hTimes
  have hMax : time (max (ofLabel left right l) (ofLabel left right r)) =
      max (left.time (-(I : ℤ))) (right.time (b - (J : ℤ))) :=
    (time_monotone left right).map_max
  rw [hMax] at hTimes
  exact hTimes

theorem floor_split (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hSum : q + r = 1) (n : ℕ) :
    ⌊q * (n : ℝ)⌋₊ + ⌊r * (n : ℝ)⌋₊ ≤ n ∧
      n ≤ ⌊q * (n : ℝ)⌋₊ + ⌊r * (n : ℝ)⌋₊ + 1 := by
  have hQ := Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg n))
  have hR := Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))
  have hQ' := Nat.lt_floor_add_one (q * (n : ℝ))
  have hR' := Nat.lt_floor_add_one (r * (n : ℝ))
  have hIdentity : q * (n : ℝ) + r * (n : ℝ) = (n : ℝ) := by rw [← add_mul, hSum, one_mul]
  constructor
  · exact_mod_cast (show (⌊q * (n : ℝ)⌋₊ : ℝ) + (⌊r * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) by linarith)
  · have h : (n : ℝ) < (⌊q * (n : ℝ)⌋₊ : ℝ) + (⌊r * (n : ℝ)⌋₊ : ℝ) + 2 := by linarith
    have h' : n < ⌊q * (n : ℝ)⌋₊ + ⌊r * (n : ℝ)⌋₊ + 2 := by exact_mod_cast h
    omega

/-- Backward rates add under chronological merging. Dependence and ties
between the two input streams are allowed. -/
theorem pointedMerge_past_average (left right : Stream) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLeft : ∀ i : ℤ, Tendsto (fun n : ℕ => left.time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-a)))
    (hRight : ∀ i : ℤ, Tendsto (fun n : ℕ => right.time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-b))) (i : ℤ) :
    Tendsto (fun n : ℕ => (pointedMerge left right).time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-(a * b / (a + b)))) := by
  obtain ⟨base, hBase⟩ := right.past (left.time 0)
  obtain ⟨top, hTop⟩ := right.future (left.time 0)
  have hB : ofLabel left right (true, base) ≤ ofLabel left right (false, 0) := by
    apply le_of_lt
    exact Prod.Lex.lt_iff.mpr (Or.inl hBase)
  have hT : ofLabel left right (false, 0) ≤ ofLabel left right (true, top) := by
    apply le_of_lt
    exact Prod.Lex.lt_iff.mpr (Or.inl hTop)
  let C := (top - base).toNat
  let q := b / (a + b)
  let r := a / (a + b)
  have hq : 0 < q := div_pos hb (add_pos ha hb)
  have hr : 0 < r := div_pos ha (add_pos ha hb)
  have hSum : q + r = 1 := by
    dsimp [q, r]
    rw [← add_div, add_comm b a, div_self (add_pos ha hb).ne']
  let L := fun n : ℕ => left.time (-((⌊q * (n : ℝ)⌋₊ : ℕ) : ℤ))
  let R := fun n : ℕ => right.time (base - ((⌊r * (n : ℝ)⌋₊ : ℕ) : ℤ))
  have hL : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 (-(a * b / (a + b)))) := by
    have h := scaledArrival_average (fun n : ℕ => left.time (0 - (n : ℤ))) (-a) q hq (hLeft 0)
    have hMean : -a * q = -(a * b / (a + b)) := by dsimp [q]; ring
    rw [hMean] at h
    simpa only [zero_sub] using h
  have hR : Tendsto (fun n => R n / (n : ℝ)) atTop (𝓝 (-(a * b / (a + b)))) := by
    have h := scaledArrival_average (fun n : ℕ => right.time (base - (n : ℤ)))
      (-b) r hr (hRight base)
    have hMean : -b * r = -(a * b / (a + b)) := by dsimp [r]; ring
    rw [hMean] at h
    exact h
  have hLow := (BilateralRates.average_add L _ hL 1).min (BilateralRates.average_add R _ hR 1)
  have hHigh := (BilateralRates.average_sub L _ hL C).max (BilateralRates.average_sub R _ hR C)
  simp only [min_self] at hLow
  simp only [max_self] at hHigh
  have hZero : Tendsto (fun n : ℕ => (pointedMerge left right).time (-(n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-(a * b / (a + b)))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
    · apply Eventually.of_forall
      intro n
      rw [min_div_div_right (Nat.cast_nonneg n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have hCount := (floor_split q r hq.le hr.le hSum (n + 1)).2
      have hIndex : -((⌊q * ((n + 1 : ℕ) : ℝ)⌋₊ + ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℤ) ≤
          -(n : ℤ) := by omega
      exact (merge_past_lower left right base hB _ _).trans
        ((pointedMerge left right).ordered hIndex)
    · filter_upwards [eventually_ge_atTop C] with n hn
      rw [max_div_div_right (Nat.cast_nonneg n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have hCount := (floor_split q r hq.le hr.le hSum (n - C)).1
      have hIndex : -(n : ℤ) ≤
          -((⌊q * ((n - C : ℕ) : ℝ)⌋₊ + ⌊r * ((n - C : ℕ) : ℝ)⌋₊ + C : ℕ) : ℤ) := by omega
      exact ((pointedMerge left right).ordered hIndex).trans
        (merge_past_upper left right base top hB hT _ _)
  apply BilateralRates.past_average _ (pointedMerge left right).ordered _ _ i
  have h := BilateralRates.average_add
    (fun n : ℕ => (pointedMerge left right).time (-(n : ℤ))) _ hZero 1
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (pointedMerge left right).time (-((n + 1 : ℕ) : ℤ)) / (n : ℝ) =
    (pointedMerge left right).time (-1 - (n : ℤ)) / (n : ℝ)
  congr 2
  omega

end ButterflyQueues.TwoSidedMerge
