module
public import ButterflyQueues.PSBusyTrace
public import ButterflyQueues.PSBusyCount
public import ButterflyQueues.LCFSParsedPacketAgreement
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSBusyInputSkeleton
open PSBusyTrace

def input (v : Trace) : ℕ × Measure ℝ := (v.1, v.2.map Prod.fst)

theorem measurable_input : Measurable input :=
  measurable_fst.prodMk ((Measure.measurable_map Prod.fst measurable_fst).comp measurable_snd)

def arrivalPoints {m : ℕ} (v : Fin m → ℝ) : Measure ℝ := Measure.sum (fun i : Fin m => Measure.dirac (v i))

def encode (m : ℕ) (v : Fin m → ℝ) : ℕ × Measure ℝ := (m + 1, Measure.dirac 0 + arrivalPoints v)

theorem measurable_encode (m : ℕ) : Measurable (encode m) :=
  measurable_const.prodMk (measurable_const.add
    (FiniteCounting.measurable_sum _ (fun i => Measure.measurable_dirac.comp (measurable_pi_apply i))))

theorem input_trace (n : ℕ) {data : PSVirtualPattern.Frame n} (hg : data ∈ PSVirtualPattern.admissible n) :
    input (trace n data) = encode (n + 1) (fun i => (PSVirtualPatternPaths.observe n data i.succ).1) := by
  apply Prod.ext
  · rfl
  · change (points (PSVirtualPatternPaths.observe n data)).map Prod.fst = _
    rw [points, Measure.map_sum measurable_fst.aemeasurable]
    simp_rw [Measure.map_dirac' measurable_fst]
    rw [Measure.sum_fintype, Fin.sum_univ_succ]
    have hm : Monotone (PSVirtualPatternPaths.births n data) := by
      intro i j hij
      exact PSVirtualPattern.clock_monotone n hg hij
    have hz := PSVirtualInputTimes.root_arrival_zero (PSVirtualPatternPaths.births n data) hm
    change Measure.dirac (PSVirtualLifetimes.arrival (PSVirtualPatternPaths.births n data) 0) + _ = _
    rw [hz]
    change Measure.dirac 0 + _ = Measure.dirac 0 + arrivalPoints _
    rw [arrivalPoints, Measure.sum_fintype]

theorem counting_ofFn {E : Type*} [MeasurableSpace E] [Inhabited E] (m : ℕ) (f : Fin m → E) :
    FiniteCounting.counting (List.ofFn f) = Measure.sum (fun i : Fin m => Measure.dirac (f i)) := by
  induction m with
  | zero => simp [LCFSChildRelabel.counting_nil, Measure.sum_fintype]
  | succ m ih =>
      rw [List.ofFn_succ, LCFSChildRelabel.counting_cons, ih]
      simp only [Measure.sum_fintype, Fin.sum_univ_succ]

theorem counting_range {E : Type*} [MeasurableSpace E] [Inhabited E] (m : ℕ) (f : ℕ → E) :
    FiniteCounting.counting ((List.range m).map f) = Measure.sum (fun i : Fin m => Measure.dirac (f i.val)) := by
  have he : List.ofFn (fun i : Fin m => f i.val) = (List.range m).map f := by
    simpa using List.ofFn_getElem_eq_map (List.range m) f
  rw [← he]
  exact counting_ofFn m _

theorem source_input (m : ℕ) (g : BilateralRenewal.Gaps) (hc : PSBusyCount.count g = m + 1) :
    input (LCFSParsedPacketAgreement.sourceTrace g) =
      encode m (PSArrivalCoordinates.cumulative m (fun i => (g (i.val : ℤ) : ℝ))) := by
  apply Prod.ext
  · exact hc
  · change (LCFSPacketLifetime.sourceMarked g).map Prod.fst = _
    unfold LCFSPacketLifetime.sourceMarked
    rw [← FiniteCounting.counting_map _ _ measurable_fst]
    simp only [List.map_map, Function.comp_def]
    change FiniteCounting.counting ((List.range (PSBusyCount.count g)).map (fun k : ℕ => BilateralRenewal.anchor g (k : ℤ))) = _
    rw [hc, counting_range, Measure.sum_fintype, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, BilateralRenewal.anchor_zero]
    change Measure.dirac 0 + _ = Measure.dirac 0 + arrivalPoints _
    rw [arrivalPoints, Measure.sum_fintype]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [BilateralRenewal.anchor_nat, PSArrivalCoordinates.cumulative_apply]
    symm
    apply Finset.sum_bij (fun j _ => j.val)
    · intro j hj; exact Finset.mem_range.mpr (by have h := (Finset.mem_filter.mp hj).2; exact Nat.lt_succ_iff.mpr h)
    · intro j hj k hk he; exact Fin.ext he
    · intro j hj
      have hji := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hji (Nat.succ_le_of_lt i.isLt)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hji⟩, rfl⟩
    · intro j hj; rfl

theorem component_source_input (rate : NNReal) (hr : 0 < rate) (m : ℕ) :
    (component rate m).map input =
      ((Measure.infinitePi (fun _ : ℕ => expMeasure rate)).restrict (PSPoissonBusyInput.busyEvent m)).map
        (fun g => encode m (PSArrivalCoordinates.cumulative m (fun i => g i.val))) := by
  cases m with
  | zero =>
      have he : (fun g : ℕ → ℝ => encode 0 (PSArrivalCoordinates.cumulative 0 (fun i => g i.val))) =
          fun _ => input single := by
        funext g
        simp [encode, input, single, arrivalPoints, Measure.sum_fintype, Measure.map_dirac']
      rw [he, Measure.map_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        ← PSBusyTermination.virtual_input_mass 0 rate hr, component,
        Measure.map_smul _ measurable_input.aemeasurable, Measure.map_dirac' measurable_input]
  | succ n =>
      rw [component, Measure.map_map measurable_input (measurable_trace n)]
      have hArr : Measurable (fun data => fun i : Fin (n + 1) => (PSVirtualPatternPaths.observe n data i.succ).1) :=
        measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i.succ).comp (PSVirtualPatternPaths.measurable_observe n)).fst)
      have hEpoch : Measurable (fun g : ℕ → ℝ => PSArrivalCoordinates.cumulative (n + 1) (fun i => g i.val)) :=
        (PSArrivalCoordinates.cumulative (n + 1)).measurable.comp (by fun_prop)
      have he := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) => μ.map (encode (n + 1)))
        (PSVirtualInputTimes.observed_source_arrival_law n rate hr)
      rw [Measure.map_map (measurable_encode _) hArr,
        Measure.map_map (measurable_encode _) hEpoch] at he
      refine (Measure.map_congr ?_).trans he
      filter_upwards [PSVirtualInputTimes.reference_admissible n rate] with data hg
      exact input_trace n hg

def sourceObservation := input ∘ LCFSParsedPacketAgreement.sourceTrace

theorem source_component_input (rate : NNReal) (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (m : ℕ) :
    (component rate m).map input =
      ((EquilibriumExponential.gapProcessLaw rate).restrict {g | PSBusyCount.count g = m + 1}).map sourceObservation := by
  have hForward : MeasurePreserving PSBusyCount.forward (EquilibriumExponential.gapProcessLaw rate)
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) := PSBusyTermination.forward_source_preserving hr
  have heSet : PSBusyCount.forward ⁻¹' PSPoissonBusyInput.busyEvent m =ᵐ[EquilibriumExponential.gapProcessLaw rate]
      {g | PSBusyCount.count g = m + 1} := PSBusyCount.ae_event_count hr hRate m
  have hp := hForward.restrict_preimage (PSPoissonBusyInput.measurableSet_busyEvent m)
  have hRestr := Measure.restrict_congr_set heSet
  rw [hRestr] at hp
  let fixedInput : (ℕ → ℝ) → ℕ × Measure ℝ :=
    fun g => encode m (PSArrivalCoordinates.cumulative m (fun i => g i.val))
  have hf : Measurable fixedInput :=
    (measurable_encode m).comp ((PSArrivalCoordinates.cumulative m).measurable.comp (by fun_prop))
  have he := congrArg (fun μ : Measure (ℕ → ℝ) => μ.map fixedInput) hp.map_eq
  rw [Measure.map_map hf hp.measurable] at he
  rw [component_source_input rate hr m]
  refine he.symm.trans (Measure.map_congr ?_)
  filter_upwards [ae_restrict_mem (measurableSet_eq_fun PSBusyCount.measurable_count measurable_const)] with g hg
  exact (source_input m g hg).symm

/-- The PS busy law and the previously constructed Poisson-source busy
law agree jointly on duration and every arrival, without any use of LCFS
service or departure behavior. -/
theorem input_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (law rate).map input = (LCFSTraceCovariance.concreteLaw (rate : ℝ)).map input := by
  let μ := EquilibriumExponential.gapProcessLaw rate
  have hm (m : ℕ) : MeasurableSet {g : BilateralRenewal.Gaps | PSBusyCount.count g = m + 1} :=
    measurableSet_eq_fun PSBusyCount.measurable_count measurable_const
  have hd : Pairwise (fun m n => Disjoint {g : BilateralRenewal.Gaps | PSBusyCount.count g = m + 1}
      {g | PSBusyCount.count g = n + 1}) := by
    intro m n hne
    apply Set.disjoint_left.mpr
    intro g hg hh
    exact hne (Nat.add_right_cancel (hg.symm.trans hh))
  have hu : (⋃ m : ℕ, {g : BilateralRenewal.Gaps | PSBusyCount.count g = m + 1}) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨PSBusyCount.count g - 1, by have hn := LCFSSourcePaths.busyCount_positive (BilateralRenewal.anchor g) 0; change 0 < PSBusyCount.count g at hn; omega⟩
  have hPart : Measure.sum (fun m => μ.restrict {g | PSBusyCount.count g = m + 1}) = μ := by
    rw [← Measure.restrict_iUnion hd hm, hu, Measure.restrict_univ]
  have hAS : AEMeasurable sourceObservation μ :=
    measurable_input.comp_aemeasurable (LCFSParsedPacketAgreement.sourceTrace_aemeasurable hr hRate)
  have hA : AEMeasurable sourceObservation (Measure.sum (fun m => μ.restrict {g | PSBusyCount.count g = m + 1})) := by
    rw [hPart]
    exact hAS
  rw [law, Measure.map_sum measurable_input.aemeasurable]
  simp_rw [source_component_input rate hr hRate]
  rw [← Measure.map_sum hA, hPart,
    LCFSParsedPacketAgreement.concreteLaw_from_source hr hRate,
    AEMeasurable.map_map_of_aemeasurable measurable_input.aemeasurable
      (LCFSParsedPacketAgreement.sourceTrace_aemeasurable hr hRate)]
  rfl
end ButterflyQueues.PSBusyInputSkeleton