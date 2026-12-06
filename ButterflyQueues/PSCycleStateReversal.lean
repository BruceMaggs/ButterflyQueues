module
public import ButterflyQueues.PSFiniteWindowReversal
public import ButterflyQueues.PSFlexibleWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSCycleStateReversal
open PSCycleGeometry PSCycleWindow PSCycleProjection PSFlexibleWindows PSTimedRecords
open LCFSStackReversal (Action elapsed)

def path (pair : PSRawCycles.Base × ℝ) : Measure (ℝ × ℝ) :=
  PSCycles.observe (PSRawCycles.record pair.1, pair.2)

theorem measurable_path : Measurable path := PSCycles.measurable_observe.comp
  ((PSRawCycles.measurable_record.comp measurable_fst).prodMk measurable_snd)

theorem path_preserving {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving path (PSRawCycles.sampleLaw rate) (PSCycles.pathLaw rate) := by
  have h : MeasurePreserving PSCycles.observe (PSCycles.sampleLaw rate) (PSCycles.pathLaw rate) :=
    ⟨PSCycles.measurable_observe, rfl⟩
  exact h.comp (PSRawCycles.record_sample_law hr hRate)

def Windows (p : Measure (ℝ × ℝ)) : Prop :=
  (∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
    PSSourcePastReplay.state T (LCFSCycles.arrivalProcess p) = PSJointQueue.pathState 0 p) ∧
  (∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
    PSSourcePastReplay.state T (PoissonDeparture.reflect (LCFSCycles.departureProcess p)) =
      PSJointQueue.pathState 0 (LCFSCycles.reversePath p))

def Reversed (p : Measure (ℝ × ℝ)) : Prop :=
  PSRegularTrace.flip (PSJointQueue.pathState 0 (LCFSCycles.reversePath p)) = PSJointQueue.pathState 0 p

theorem measurableSet_reversed : MeasurableSet {p | Reversed p} :=
  LCFSStationaryReconstruction.measurableSet_state_eq
    (PSFiniteReconstruction.measurable_flip.comp
      ((PSJointQueue.measurable_pathState 0).comp LCFSCycles.measurable_reversePath))
    (PSJointQueue.measurable_pathState 0)

def Witness (data : PSRawCycles.Base) (a : ℤ) (n : ℕ) (actions : List Action) : Prop :=
  PSRegularTrace.Evolution [] actions [] ∧
  (elapsed actions : ℝ) = idleCut data (a + n) - clear data a ∧
  ∀ arrival : Bool, ((path (data, 0)).map (coordinate arrival)).restrict
    (Ioc (clear data a) (idleCut data (a + n))) = recordMeasure arrival (clear data a) actions

theorem exists_witness (data : PSRawCycles.Base)
    (hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)))
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (a : ℤ) (n : ℕ) : ∃ actions, Witness data a n actions := by
  simpa only [Witness, path, sub_zero] using PSFlexibleWindows.physical_window data hv hIdle 0 a n

theorem shifted_witness {data : PSRawCycles.Base} {a : ℤ} {n : ℕ} {actions : List Action}
    (hw : Witness data a n actions) (phase : ℝ) (arrival : Bool) :
    ((path (data, phase)).map (coordinate arrival)).restrict
      (Ioc (clear data a - phase) (idleCut data (a + n) - phase)) =
        recordMeasure arrival (clear data a - phase) actions := by
  have hRecord := hw.2.2 arrival
  change ((PSCycles.observe (PSRawCycles.record data, 0)).map (coordinate arrival)).restrict
    (Ioc (clear data a) (idleCut data (a + n))) = recordMeasure arrival (clear data a) actions at hRecord
  change ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
    (Ioc (clear data a - phase) (idleCut data (a + n) - phase)) = _
  rw [PSCyclePhaseWindow.observed_phase]
  have hL : clear data a - phase = -phase + clear data a := by ring
  have hU : idleCut data (a + n) - phase = -phase + idleCut data (a + n) := by ring
  rw [hL, hU, PSCyclePhaseWindow.restrict_translate, hRecord,
    PSPhysicalCycleWindows.recordMeasure_translate, PSCyclePhaseWindow.translate_comp,
    ← PSPhysicalCycleWindows.recordMeasure_translate]
theorem phase_reversal (data : PSRawCycles.Base) (hIdle : ∀ i, 0 < (data.2 i : ℝ))
    (word : ℤ → ℕ → List Action) (hw : ∀ a n, Witness data a n (word a n)) (phase : ℝ)
    (hAvoid : ∀ a n t, t ∈ PSTraceLocation.boundaries (word a n) → phase ≠ clear data a + (t : ℝ))
    (hWindows : Windows (path (data, phase))) : Reversed (path (data, phase)) := by
  obtain ⟨⟨NF, hForward⟩, ⟨NB, hBackward⟩⟩ := hWindows
  obtain ⟨q, hq⟩ := ((start_neg_tendsto data).eventually
    (eventually_lt_atBot (phase - (NF : ℝ) - 1))).exists
  obtain ⟨k, hk⟩ := ((start_tendsto data).eventually
    (eventually_gt_atTop (phase + (NB : ℝ) + 1))).exists
  let a : ℤ := -(q : ℤ)
  let b : ℤ := (k : ℤ) + 1
  let n : ℕ := (b - a).toNat
  have hIndex : a + (n : ℤ) = b := by dsimp [a, b, n]; omega
  have hClearStart : clear data a ≤ start data a := by
    unfold clear
    have h := (data.2 (a - 1)).coe_nonneg
    linarith
  have hBefore : clear data a < phase - (NF : ℝ) - 1 := hClearStart.trans_lt hq
  have hStartIdle : start data k ≤ idleCut data b := by
    change start data k ≤ idleCut data ((k : ℤ) + 1)
    rw [idleCut, clear_succ]
    have hN := Nat.cast_nonneg (α := ℝ) (PSRawBusy.record (data.1 k)).1
    have hI := (data.2 (((k : ℤ) + 1) - 1)).coe_nonneg
    linarith
  have hAfter : phase + (NB : ℝ) + 1 < idleCut data b := hk.trans_le hStartIdle
  let L : ℝ := clear data a - phase
  let U : ℝ := idleCut data b - phase
  have hL : L < 0 := by dsimp [L]; have hNF := Nat.cast_nonneg (α := ℝ) NF; linarith
  have hU : 0 < U := by dsimp [U]; have hNB := Nat.cast_nonneg (α := ℝ) NB; linarith
  have hNF : (NF : NNReal) ≤ (-L).toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_natCast, Real.coe_toNNReal _ (by linarith : 0 ≤ -L)]
    dsimp [L]
    linarith
  have hNB : (NB : NNReal) ≤ U.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_natCast, Real.coe_toNNReal _ hU.le]
    dsimp [U]
    linarith
  let μ : Bool → Measure ℝ := fun arrival => (path (data, phase)).map (coordinate arrival)
  have hPhys := hw a n
  have hDuration : (elapsed (word a n) : ℝ) = U - L := by
    rw [hPhys.2.1, hIndex]
    dsimp [L, U]
    ring
  have hRecords (arrival : Bool) : (μ arrival).restrict (Ioc L U) = recordMeasure arrival L (word a n) := by
    have h := shifted_witness hPhys phase arrival
    simpa only [hIndex] using h
  have hCut : (-L).toNNReal ∉ PSTraceLocation.boundaries (word a n) := by
    intro ht
    apply hAvoid a n (-L).toNNReal ht
    rw [Real.coe_toNNReal _ (by linarith : 0 ≤ -L)]
    dsimp [L]
    ring
  have hDepEnd : μ false {U} = 0 :=
    no_atom_idle_phase false data phase b (idleCut data b)
      (idleCut_between data hIdle b).1 (idleCut_between data hIdle b).2
  have hTrue : coordinate true = Prod.fst := by funext p; rfl
  have hFalse : coordinate false = Prod.snd := by funext p; rfl
  have hF : PSSourcePastReplay.state (-L).toNNReal (μ true) = PSJointQueue.pathState 0 (path (data, phase)) := by
    simpa only [μ, hTrue, LCFSCycles.arrivalProcess] using hForward _ hNF
  have hB : PSSourcePastReplay.state U.toNNReal (PoissonDeparture.reflect (μ false)) =
      PSJointQueue.pathState 0 (LCFSCycles.reversePath (path (data, phase))) := by
    simpa only [μ, hFalse, LCFSCycles.departureProcess] using hBackward _ hNB
  exact PSFiniteWindowReversal.finite_reversal μ L U (word a n) hPhys.1 hDuration hRecords
    hL hU hCut hDepEnd _ _ hF hB
theorem ae_phase (data : PSRawCycles.Base)
    (hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)))
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) :
    ∀ᵐ phase : ℝ ∂volume, Windows (path (data, phase)) → Reversed (path (data, phase)) := by
  choose word hw using (fun (a : ℤ) (n : ℕ) => exists_witness data hv hIdle a n)
  have hAvoid (a : ℤ) (n : ℕ) : ∀ᵐ phase : ℝ ∂volume,
      ∀ t ∈ PSTraceLocation.boundaries (word a n), phase ≠ clear data a + (t : ℝ) := by
    have h := (((PSTraceLocation.boundaries (word a n)).map
      (fun t : NNReal => clear data a + (t : ℝ))).toFinset.finite_toSet).countable.ae_notMem
        (volume : Measure ℝ)
    filter_upwards [h] with phase hp
    intro t ht he
    apply hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, he.symm⟩)
  have hAll : ∀ᵐ phase : ℝ ∂volume, ∀ a n t,
      t ∈ PSTraceLocation.boundaries (word a n) → phase ≠ clear data a + (t : ℝ) :=
    (ae_all_iff).mpr (fun a => (ae_all_iff).mpr (fun n => hAvoid a n))
  filter_upwards [hAll] with phase hp
  exact phase_reversal data hIdle word hw phase hp
end ButterflyQueues.PSCycleStateReversal