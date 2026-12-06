module
public import ButterflyQueues.PSCycleGeometry
public import ButterflyQueues.PSWordComposition
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSCycleWindow
open PSCycleGeometry

def clear (data : PSRawCycles.Base) (i : ℤ) : ℝ := start data i - (data.2 (i - 1) : ℝ)

theorem clear_succ (data : PSRawCycles.Base) (i : ℤ) :
    clear data (i + 1) = start data i + ((PSRawBusy.record (data.1 i)).1 : ℝ) := by
  simp only [clear, start_succ, add_sub_cancel_right]

theorem clear_step (data : PSRawCycles.Base) (i : ℤ) :
    clear data (i + 1) = clear data i + (data.2 (i - 1) : ℝ) + (PSRawBusy.record (data.1 i)).1 := by
  rw [clear_succ, clear]
  ring

theorem clear_monotone (data : PSRawCycles.Base) : Monotone (clear data) := by
  apply monotone_int_of_le_succ
  intro i
  rw [clear_step]
  have hIdle := (data.2 (i - 1)).coe_nonneg
  have hN := Nat.cast_nonneg (α := ℝ) (PSRawBusy.record (data.1 i)).1
  linarith

def indices (a : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => a :: indices (a + 1) n

def blocks (data : PSRawCycles.Base) (a : ℤ) (n : ℕ) : List PSWordComposition.Block :=
  PSWordComposition.indexed data (indices a n)

theorem blocks_zero (data : PSRawCycles.Base) (a : ℤ) : blocks data a 0 = [] := rfl

theorem blocks_succ (data : PSRawCycles.Base) (a : ℤ) (n : ℕ) :
    blocks data a (n + 1) = (PSRawBusy.record (data.1 a), data.2 (a - 1)) :: blocks data (a + 1) n := rfl

theorem duration (data : PSRawCycles.Base) (a : ℤ) (n : ℕ) :
    (PSWordComposition.duration (blocks data a n) : ℝ) = clear data (a + n) - clear data a := by
  induction n generalizing a with
  | zero => simp [blocks_zero, PSWordComposition.duration]
  | succ n ih =>
      rw [blocks_succ, PSWordComposition.duration, NNReal.coe_add, NNReal.coe_add, ih]
      have h := clear_step data a
      have he : a + 1 + (n : ℤ) = a + ((n + 1 : ℕ) : ℤ) := by omega
      rw [he]
      dsimp only
      rw [NNReal.coe_natCast]
      linarith

theorem physical {data : PSRawCycles.Base} (hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)))
    (a : ℤ) (n : ℕ) : PSWordComposition.Realizes
      (PSWordComposition.duration (blocks data a n)) (PSWordComposition.arrivals (blocks data a n))
      (PSWordComposition.departures (blocks data a n)) := by
  apply PSWordComposition.concatenate
  intro block hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact hv i
def translate (s : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => s + x)

theorem translate_add (s : ℝ) (μ ν : Measure ℝ) : translate s (μ + ν) = translate s μ + translate s ν :=
  Measure.map_add μ ν (by fun_prop)

theorem translate_shift (s : ℝ) (t : NNReal) (μ : Measure ℝ) :
    translate s (PSWordComposition.shift t μ) = translate (s + t) μ := by
  unfold translate PSWordComposition.shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  exact (add_assoc _ _ _).symm

def localInput (f : PSBusyTrace.Point → ℝ) : List PSWordComposition.Block → Measure ℝ
  | [] => 0
  | block :: rest => PSWordComposition.shift block.2 (block.1.2.map f) +
      PSWordComposition.shift (block.2 + block.1.1) (localInput f rest)

def window (f : PSBusyTrace.Point → ℝ) (data : PSRawCycles.Base) (a : ℤ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => (PSRawBusy.record (data.1 a)).2.map (fun p => start data a + f p) +
      window f data (a + 1) n

theorem translate_localInput (f : PSBusyTrace.Point → ℝ) (hf : Measurable f)
    (data : PSRawCycles.Base) (a : ℤ) (n : ℕ) :
    translate (clear data a) (localInput f (blocks data a n)) = window f data a n := by
  induction n generalizing a with
  | zero => simp [blocks_zero, localInput, translate, window]
  | succ n ih =>
      rw [blocks_succ, localInput, translate_add, translate_shift, translate_shift]
      have hStart : clear data a + (data.2 (a - 1) : ℝ) = start data a := by
        rw [clear, sub_add_cancel]
      have hClear : clear data a + ((data.2 (a - 1) + (PSRawBusy.record (data.1 a)).1 : NNReal) : ℝ) =
          clear data (a + 1) := by
        rw [NNReal.coe_add, NNReal.coe_natCast, clear_step]
        ring
      dsimp only
      rw [hStart, hClear, ih, window]
      congr 1
      unfold translate
      rw [Measure.map_map (by fun_prop) hf]
      rfl
end ButterflyQueues.PSCycleWindow