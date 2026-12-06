module
public import ButterflyQueues.PSVirtualScheduleTrace
public import ButterflyQueues.PSBusyInputSkeleton
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSBusyTraceValidity
open PSBusyTrace
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times)
open PSVirtualDepartureTrace (departureTimes)

/-- A physical PS trace realizes both point-process marginals of a finite
packet-lifetime record, with the correct total unit work. -/
def Valid (value : Trace) : Prop := ∃ a : List Action,
  PSRegularTrace.Evolution [] a [] ∧ elapsed a = (value.1 : NNReal) ∧
  FiniteCounting.counting ((times 0 a).map (fun t : NNReal => (t : ℝ))) = value.2.map Prod.fst ∧
  FiniteCounting.counting ((departureTimes 0 a).map (fun t : NNReal => (t : ℝ))) = value.2.map Prod.snd

theorem clock_coe {m : ℕ} (b : Fin m → NNReal) (s : NNReal) :
    (PSVirtualEvolution.clock (List.ofFn b) s : ℝ) =
      PSVirtualLifetimes.clock (fun i => (b i : ℝ)) s := by
  simp only [PSVirtualEvolution.clock, List.map_ofFn, List.sum_ofFn, NNReal.coe_sum,
    NNReal.coe_min, NNReal.coe_one, NNReal.coe_sub_def, PSVirtualLifetimes.clock, PSVirtualLifetimes.clip, max_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Function.comp_def, NNReal.coe_min, NNReal.coe_sub_def, max_comm]

theorem coordinate_points {E : Type*} [MeasurableSpace E] [Inhabited E] {m : ℕ}
    (v : Fin m → Point) (f : Point → E) (hf : Measurable f) :
    (points v).map f = FiniteCounting.counting (List.ofFn (fun i => f (v i))) := by
  rw [points, Measure.map_sum hf.aemeasurable, PSBusyInputSkeleton.counting_ofFn]
  simp_rw [Measure.map_dirac' hf]

def finiteTrace {m : ℕ} (b : Fin m → ℝ) : Trace :=
  (m, points (fun i => (PSVirtualLifetimes.arrival b i, PSVirtualLifetimes.departure b i)))

theorem nnvector_valid {m : ℕ} (b : Fin m → NNReal) (hm : Monotone b) :
    Valid (finiteTrace (fun i => (b i : ℝ))) := by
  let born := List.ofFn b
  let endpoint : NNReal := (∑ i, b i) + 1
  have ho : born.Pairwise (· ≤ ·) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hm hij.le
  have hEnd : ∀ x ∈ born, x + 1 ≤ endpoint := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply add_le_add _ le_rfl
    exact Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)
  obtain ⟨a, ha, he, hi, hd⟩ := PSVirtualScheduleTrace.complete_trace born ho endpoint hEnd
  have hClock (t : NNReal) : (PSVirtualEvolution.clock born t : ℝ) =
      PSVirtualLifetimes.clock (fun i => (b i : ℝ)) t := clock_coe b t
  have hInput : (times 0 a).map (fun t : NNReal => (t : ℝ)) =
      List.ofFn (fun i => PSVirtualLifetimes.arrival (fun j => (b j : ℝ)) i) := by
    rw [hi, List.map_map, List.map_ofFn]
    change List.ofFn _ = _
    apply congrArg List.ofFn
    funext i
    exact hClock (b i)
  have hOutput := congrArg (fun μ : Measure NNReal => μ.map (fun t : NNReal => (t : ℝ))) hd
  rw [← FiniteCounting.counting_map _ _ measurable_coe_nnreal_real,
    ← FiniteCounting.counting_map _ _ measurable_coe_nnreal_real] at hOutput
  have hList : (List.map (fun b => PSVirtualEvolution.clock born (b + 1)) born).map (fun t : NNReal => (t : ℝ)) =
      List.ofFn (fun i => PSVirtualLifetimes.departure (fun j => (b j : ℝ)) i) := by
    rw [List.map_map, List.map_ofFn]
    change List.ofFn _ = _
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    rw [hClock]
    simp only [NNReal.coe_add, NNReal.coe_one]
    rfl
  rw [hList] at hOutput
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · simpa only [born, List.length_ofFn, finiteTrace] using he
  · rw [hInput]
    exact (coordinate_points (fun i => (PSVirtualLifetimes.arrival (fun j => (b j : ℝ)) i, PSVirtualLifetimes.departure (fun j => (b j : ℝ)) i)) Prod.fst measurable_fst).symm
  · exact hOutput.trans (coordinate_points (fun i => (PSVirtualLifetimes.arrival (fun j => (b j : ℝ)) i, PSVirtualLifetimes.departure (fun j => (b j : ℝ)) i)) Prod.snd measurable_snd).symm

theorem realvector_valid {m : ℕ} (b : Fin m → ℝ) (hm : Monotone b) (hn : ∀ i, 0 ≤ b i) : Valid (finiteTrace b) := by
  have hmono : Monotone (fun i => Real.toNNReal (b i)) := fun i j hij => Real.toNNReal_mono (hm hij)
  have he : (fun i => (Real.toNNReal (b i) : ℝ)) = b := funext (fun i => Real.coe_toNNReal _ (hn i))
  have hValid := nnvector_valid (fun i => Real.toNNReal (b i)) hmono
  rwa [he] at hValid

theorem trace_valid (n : ℕ) {data : PSVirtualPattern.Frame n} (hg : data ∈ PSVirtualPattern.admissible n) :
    Valid (trace n data) := by
  have hm : Monotone (PSVirtualPatternPaths.births n data) := by
    intro i j hij
    exact PSVirtualPattern.clock_monotone n hg hij
  have hn : ∀ i, 0 ≤ PSVirtualPatternPaths.births n data i := by
    intro i
    have he := hm (Fin.zero_le i)
    change PSVirtualPattern.clock n data 0 ≤ PSVirtualPattern.clock n data i at he
    rw [PSVirtualPattern.clock_zero] at he
    exact he
  exact realvector_valid (PSVirtualPatternPaths.births n data) hm hn
theorem single_valid : Valid single := by
  have h := nnvector_valid (fun _ : Fin 1 => (0 : NNReal)) (by intro i j hij; rfl)
  have he : finiteTrace (fun _ : Fin 1 => (0 : ℝ)) = single := by
    simp [finiteTrace, single, points, Measure.sum_fintype,
      PSVirtualLifetimes.arrival, PSVirtualLifetimes.departure,
      PSVirtualLifetimes.clock, PSVirtualLifetimes.clip]
  simpa only [NNReal.coe_zero, he] using h
end ButterflyQueues.PSBusyTraceValidity