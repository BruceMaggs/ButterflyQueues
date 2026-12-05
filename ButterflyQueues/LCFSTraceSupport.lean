module
public import ButterflyQueues.LCFSSourceRegeneration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTraceSupport
open LCFSAssemblyPermutation BilateralRenewal LCFSSourcePaths

def outside (n : ℕ) : Set (ℝ × ℝ) :=
  {point | ¬ (0 ≤ point.1 ∧ point.1 < point.2 ∧ point.2 ≤ (n : ℝ))}

theorem measurableSet_outside (n : ℕ) : MeasurableSet (outside n) :=
  ((measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))).compl

def Supported (value : Trace) : Prop := value.2 (outside value.1) = 0

theorem measurableSet_supported : MeasurableSet {value | Supported value} := by
  have hEval : Measurable (fun value : Trace => value.2 (outside value.1)) :=
    FiniteListSpace.measurable_eval (fun value : Trace => fun n => value.2 (outside n))
      (fun n => (Measure.measurable_coe (measurableSet_outside n)).comp measurable_snd)
      Prod.fst measurable_fst
  exact measurableSet_eq_fun hEval measurable_const

theorem counting_zero_of_avoid {E : Type*} [MeasurableSpace E] [Inhabited E]
    (points : List E) (events : Set E) (hEvents : MeasurableSet events)
    (hAvoid : ∀ point ∈ points, point ∉ events) : FiniteCounting.counting points events = 0 := by
  induction points with
  | nil => rw [LCFSChildRelabel.counting_nil]; rfl
  | cons point rest ih =>
    rw [LCFSChildRelabel.counting_cons, add_apply, Measure.dirac_apply' _ hEvents,
      Set.indicator_of_notMem (hAvoid point (List.mem_cons_self)), zero_add]
    exact ih (fun p hp => hAvoid p (List.mem_cons_of_mem _ hp))

/-- Every packet recorded in a real source busy block is born after its
root and completes by the root's finite completion time. -/
theorem sourceTrace_supported (gaps : Gaps) (hc : ∃ n, Clears (anchor gaps) 0 n) :
    Supported (LCFSParsedPacketAgreement.sourceTrace gaps) := by
  apply counting_zero_of_avoid _ _ (measurableSet_outside _)
  intro point hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  have hkN : k < busyCount (anchor gaps) 0 := List.mem_range.mp hk
  have hNonneg : 0 ≤ anchor gaps (k : ℤ) := by
    simpa only [anchor_zero] using anchor_monotone gaps (show (0 : ℤ) ≤ k by omega)
  have hCompletion : departure (anchor gaps) (k : ℤ) ≤ (busyCount (anchor gaps) 0 : ℝ) := by
    by_cases hk0 : k = 0
    · subst k
      simp only [Nat.cast_zero, departure, anchor_zero, zero_add, le_refl]
    · have hArrival := (busyCount_spec (anchor gaps) 0 hc).2 k (by omega) hkN
      simp only [zero_add, anchor_zero] at hArrival
      have hkReal : (k : ℝ) < busyCount (anchor gaps) 0 := by exact_mod_cast hkN
      have hNested := departure_nested_or_disjoint (anchor gaps) (anchor_monotone gaps)
        (show (0 : ℤ) < k by omega) hc
      simp only [departure, anchor_zero, zero_add] at hNested ⊢
      rcases hNested with hn | hd
      · exact hn.le
      · linarith
  change ¬ ¬ (0 ≤ anchor gaps (k : ℤ) ∧
    anchor gaps (k : ℤ) < departure (anchor gaps) (k : ℤ) ∧
    departure (anchor gaps) (k : ℤ) ≤ (busyCount (anchor gaps) 0 : ℝ))
  exact not_not.mpr ⟨hNonneg, departure_gt_arrival _ _, hCompletion⟩

/-- The actual concrete trace law is supported on valid packet lifetimes
inside its own duration, jointly with its work count. -/
theorem concreteLaw_supported {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ value ∂LCFSTraceCovariance.concreteLaw (rate : ℝ), Supported value := by
  rw [LCFSParsedPacketAgreement.concreteLaw_from_source hr hRate]
  apply (ae_map_iff (LCFSParsedPacketAgreement.sourceTrace_aemeasurable hr hRate)
    measurableSet_supported).2
  filter_upwards [ae_busyCount_finite hr hRate] with gaps hc
  exact sourceTrace_supported gaps (hc 0)

end ButterflyQueues.LCFSTraceSupport
