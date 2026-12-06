module
public import ButterflyQueues.PSPoissonBusyInput
public import ButterflyQueues.LCFSSourcePaths
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSBusyTermination

def epoch (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, g k

theorem gapGood_prefix (m : ℕ) (g : ℕ → ℝ)
    (hp : ∀ i < m, 0 < g i)
    (hb : ∀ k, 0 < k → k ≤ m → epoch g k < (k : ℝ)) :
    PSArrivalCoordinates.GapGood (fun i : Fin m => g i.val) := by
  induction m with
  | zero => trivial
  | succ m ih =>
      refine ⟨ih (fun i hi => hp i (by omega)) (fun k hk hkm => hb k hk (by omega)), hp m (by omega), ?_⟩
      have he := hb (m + 1) (by omega) le_rfl
      simpa only [epoch, Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one] using he

theorem busyEvent_of_first_clearing (m : ℕ) (g : ℕ → ℝ)
    (hp : ∀ i, 0 < g i)
    (hb : ∀ k, 0 < k → k ≤ m → epoch g k < (k : ℝ))
    (hc : (m + 1 : ℝ) ≤ epoch g (m + 1)) : g ∈ PSPoissonBusyInput.busyEvent m := by
  have hg := gapGood_prefix m g (fun i _ => hp i) hb
  change max 0 ((m + 1 : ℝ) - ∑ i : Fin m, g i.val) ≤ g m ∧ _
  refine ⟨max_le (hp m).le ?_, hg, Set.mem_univ _⟩
  rw [Fin.sum_univ_eq_sum_range]
  simp only [epoch, Finset.sum_range_succ] at hc
  linarith

/-- This is a projection of the already constructed bilateral Poisson
gap source; no new recurrence or strong-law hypothesis is postulated. -/
theorem forward_source_preserving {rate : NNReal} (hr : 0 < rate) :
    MeasurePreserving (fun g : BilateralRenewal.Gaps => fun n : ℕ => (g (n : ℤ) : ℝ))
      (EquilibriumExponential.gapProcessLaw rate)
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) := by
  letI := EquilibriumExponential.gapMeasure_probability hr
  letI := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have hNat : MeasurePreserving (fun gaps : BilateralRenewal.Gaps => fun n : ℕ => gaps (n : ℤ))
      (EquilibriumExponential.gapProcessLaw rate)
      (Measure.infinitePi (fun _ : ℕ => EquilibriumExponential.gapMeasure rate)) := by
    refine ⟨by fun_prop, ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => EquilibriumExponential.gapMeasure rate)
      (fun a b h => Int.ofNat_injective h)
  have hReal : MeasurePreserving (fun g : ℕ → NNReal => fun n : ℕ => (g n : ℝ))
      (Measure.infinitePi (fun _ : ℕ => EquilibriumExponential.gapMeasure rate))
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_coe_nnreal_real)]
    simp_rw [EquilibriumExponential.gapMeasure_map_coe hr]
  exact hReal.comp hNat

/-- Every stable Poisson input has a finite PS unit-work busy input
pattern almost surely. The clearing criterion depends only on total work. -/
theorem ae_busy_event {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => expMeasure rate),
      ∃ m, g ∈ PSPoissonBusyInput.busyEvent m := by
  have hm : MeasurableSet {g : ℕ → ℝ | ∃ m, g ∈ PSPoissonBusyInput.busyEvent m} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion PSPoissonBusyInput.measurableSet_busyEvent
  rw [← (forward_source_preserving hr).map_eq]
  apply (ae_map_iff (forward_source_preserving hr).measurable.aemeasurable hm).mpr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate,
    EquilibriumExponential.gaps_ae_positive hr] with gaps hc hp
  let N := LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0
  have hn : 0 < N := LCFSSourcePaths.busyCount_positive _ _
  have hs := LCFSSourcePaths.busyCount_spec (BilateralRenewal.anchor gaps) 0 (hc 0)
  refine ⟨N - 1, busyEvent_of_first_clearing (N - 1) _ (fun i => by exact_mod_cast hp (i : ℤ)) ?_ ?_⟩
  · intro k hk hkm
    have hb := hs.2 k hk (by dsimp [N] at *; omega)
    simpa only [BilateralRenewal.anchor_zero, BilateralRenewal.anchor_nat, zero_add, epoch] using hb
  · have hN : N - 1 + 1 = N := by omega
    have hReal : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN
    have hb := hs.1
    simp only [LCFSSourcePaths.departure, BilateralRenewal.anchor_zero, zero_add] at hb
    change (N : ℝ) ≤ BilateralRenewal.anchor gaps (N : ℤ) at hb
    simpa only [hN, BilateralRenewal.anchor_nat, epoch, Nat.cast_add, Nat.cast_one, hReal] using hb

theorem gapGood_bound (m : ℕ) (g : ℕ → ℝ)
    (hg : PSArrivalCoordinates.GapGood (fun i : Fin m => g i.val)) :
    ∀ k, 0 < k → k ≤ m → epoch g k < (k : ℝ) := by
  induction m with
  | zero => intro k hk hkm; omega
  | succ m ih =>
      intro k hk hkm
      by_cases he : k = m + 1
      · subst k
        simpa only [Fin.sum_univ_eq_sum_range, epoch, Nat.cast_add, Nat.cast_one] using hg.2.2
      · exact ih hg.1 k hk (by omega)

theorem busyEvent_clears (m : ℕ) (g : ℕ → ℝ) (hg : g ∈ PSPoissonBusyInput.busyEvent m) :
    (m + 1 : ℝ) ≤ epoch g (m + 1) := by
  have hb : (m + 1 : ℝ) - ∑ i : Fin m, g i.val ≤ g m := (le_max_right _ _).trans hg.1
  rw [Fin.sum_univ_eq_sum_range] at hb
  simp only [epoch, Finset.sum_range_succ]
  linarith

theorem busyEvents_disjoint : Pairwise (fun m n =>
    Disjoint (PSPoissonBusyInput.busyEvent m) (PSPoissonBusyInput.busyEvent n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro g hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have hb := gapGood_bound n g hn.2.1 (m + 1) (by omega) (by omega)
    have hc := busyEvent_clears m g hm
    have he : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [he] at hb
    exact (not_lt_of_ge hc) hb
  · have hb := gapGood_bound m g hm.2.1 (n + 1) (by omega) (by omega)
    have hc := busyEvent_clears n g hn
    have he : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [he] at hb
    exact (not_lt_of_ge hc) hb

/-- The stopped busy-input laws exhaust the original probability measure;
no normalization of a candidate virtual law is assumed. -/
theorem source_busy_partition {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Measure.sum (fun m => (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).restrict
      (PSPoissonBusyInput.busyEvent m)) = Measure.infinitePi (fun _ : ℕ => expMeasure rate) := by
  rw [← Measure.restrict_iUnion busyEvents_disjoint PSPoissonBusyInput.measurableSet_busyEvent]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_busy_event hr hRate] with g hg
  exact Set.mem_iUnion.mpr hg

theorem virtual_input_mass (m : ℕ) (rate : NNReal) (hr : 0 < rate) :
    PSPoissonBusyInput.virtualInputLaw m rate Set.univ =
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) (PSPoissonBusyInput.busyEvent m) := by
  have hp := PSPoissonBusyInput.virtual_input_identification m rate (show (0 : ℝ) < rate from hr)
  have he := congrArg (fun μ : Measure (Fin m → ℝ) => μ Set.univ) hp.map_eq
  have hEpoch : Measurable (fun g : ℕ → ℝ => PSArrivalCoordinates.cumulative m (fun i => g i.val)) :=
    (PSArrivalCoordinates.cumulative m).measurable.comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val))
  rw [Measure.map_apply hp.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply hEpoch MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at he
  exact he

/-- Probability normalization of all virtual busy patterns follows from
the original stable source and its disjoint finite stopping events. -/
theorem virtual_busy_mass_one {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∑' m, PSPoissonBusyInput.virtualInputLaw m rate Set.univ = 1 := by
  letI := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have he := congrArg (fun μ : Measure (ℕ → ℝ) => μ Set.univ) (source_busy_partition hr hRate)
  rw [Measure.sum_apply _ MeasurableSet.univ, measure_univ] at he
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at he
  simpa only [virtual_input_mass _ rate hr] using he
end ButterflyQueues.PSBusyTermination