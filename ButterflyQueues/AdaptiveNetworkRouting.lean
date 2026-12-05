module
public import ButterflyQueues.NestedRoutingLaw
public import ButterflyQueues.FiniteQueueMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ButterflyQueues.AdaptiveNetworkRouting
open Butterfly TailCoupling
variable {d : ℕ}

def alignmentOffset (x : Inputs d × Inputs d) (v : Address d) : ℤ :=
  ((alignment (x.1 v) (x.2 v)).1 : ℤ) - ((alignment (x.1 v) (x.2 v)).2 : ℤ)

theorem measurable_alignmentOffset (v : Address d) : Measurable (fun x => alignmentOffset x v) := by
  have h := measurable_alignment (fun x : Inputs d × Inputs d => x.1 v)
    (fun x => x.2 v) (fun n => (measurable_pi_apply n).comp ((measurable_pi_apply v).comp measurable_fst))
    (fun n => (measurable_pi_apply n).comp ((measurable_pi_apply v).comp measurable_snd))
  exact ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp h.fst).sub
    ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp h.snd)

theorem shifted_natural (x : Inputs d × Inputs d) (marks : Marks d) (v : Address d) (n : ℕ) :
    StationaryRouting.shiftFamily marks (alignmentOffset x) v (n : ℤ) =
      coupledMarks (x.1 v) (x.2 v) (marks v) n := by
  dsimp only [StationaryRouting.shiftFamily, StationaryRouting.shift, alignmentOffset, coupledMarks]
  congr 1
  omega

theorem measurable_step (stage : Fin d) (first second : InitialLayer d) :
    Measurable (fun pair : (Inputs d × Inputs d) × Marks d => step stage first second pair.2 pair.1) := by
  have hShift := StationaryRouting.measurable_random_shiftFamily
    (alignmentOffset (d := d)) (fun v => measurable_alignmentOffset v)
  have hL (v : Address d) (port : Bool) (n : ℕ) : Measurable
      (fun pair : (Inputs d × Inputs d) × Marks d => leftOutput pair.1 first pair.2 v port n) :=
    measurable_output (first v port) _
      (fun k => measurable_select _ _
        (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst.fst))
        (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) port k) n
  have hR (v : Address d) (port : Bool) (n : ℕ) : Measurable
      (fun pair : (Inputs d × Inputs d) × Marks d => rightOutput pair.1 second pair.2 v port n) := by
    have h := measurable_output (second v port)
      (fun pair : (Inputs d × Inputs d) × Marks d => fun k =>
        pair.1.2 v (Nat.nth (fun j => StationaryRouting.shiftFamily pair.2
          (alignmentOffset pair.1) v (j : ℤ) = port) k))
      (fun k => measurable_select _ _
        (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst.snd))
        (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp hShift)) port k) n
    unfold rightOutput
    simpa only [shifted_natural] using h
  exact (measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    measurable_merge _ _ (hL v false) (hL (flipBit stage v) true) n))).prodMk
      (measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
        measurable_merge _ _ (hR v false) (hR (flipBit stage v) true) n)))

variable {Ω : Type} [MeasurableSpace Ω]
abbrev History (Ω : Type) (d : ℕ) := NestedRoutingLaw.History Ω (Address d)

/-- Actual coupled inputs obtained by revealing one original routing
layer at a time. The same merge and queue functions define both sides. -/
def inputs (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d) :
    (n : ℕ) → History Ω d n → Inputs d × Inputs d
  | 0, source => external source
  | n + 1, pair => if h : n < d then
      step ⟨n, h⟩ (first ⟨n, h⟩) (second ⟨n, h⟩) pair.2 (inputs first second external n pair.1)
    else inputs first second external n pair.1

theorem measurable_inputs (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) (n : ℕ) : Measurable (inputs first second external n) := by
  induction n with
  | zero => exact hExternal
  | succ n ih =>
    change Measurable (fun pair : History Ω d n × Marks d => if h : n < d then
      step ⟨n, h⟩ (first ⟨n, h⟩) (second ⟨n, h⟩) pair.2 (inputs first second external n pair.1)
      else inputs first second external n pair.1)
    by_cases hn : n < d
    · simp only [dite_eq_left hn]
      exact (measurable_step ⟨n, hn⟩ (first ⟨n, hn⟩) (second ⟨n, hn⟩)).comp
        ((ih.comp measurable_fst).prodMk measurable_snd)
    · simpa only [dite_eq_right hn, Function.comp_def] using ih.comp measurable_fst

def offset (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (n : ℕ) (history : History Ω d n) : Address d → ℤ :=
  alignmentOffset (inputs first second external n history)

theorem measurable_offset (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) (n : ℕ) (v : Address d) :
    Measurable (fun history => offset first second external n history v) :=
  (measurable_alignmentOffset v).comp (measurable_inputs first second external hExternal n)

/-- The complete recursively aligned routing history preserves its
original product law, jointly with the entire original upstream source. -/
theorem history_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) (n : ℕ) :
    MeasurePreserving (NestedRoutingLaw.transform (offset first second external) n)
      (NestedRoutingLaw.law μ p n) (NestedRoutingLaw.law μ p n) :=
  NestedRoutingLaw.transform_preserving μ p (offset first second external)
    (fun n v => measurable_offset first second external hExternal n v) n
/-- Ordinary FIFO propagation with the supplied routing choices. -/
def singleStep (stage : Fin d) (initial : InitialLayer d) (marks : Marks d) (incoming : Inputs d) : Inputs d :=
  fun v => mergeArrivals
    (output (initial v false) (fun n => incoming v (Nat.nth (fun k : ℕ => marks v (k : ℤ) = false) n)))
    (output (initial (flipBit stage v) true)
      (fun n => incoming (flipBit stage v) (Nat.nth (fun k : ℕ => marks (flipBit stage v) (k : ℤ) = true) n)))

theorem singleStep_right (stage : Fin d) (first second : InitialLayer d)
    (marks : Marks d) (x : Inputs d × Inputs d) :
    singleStep stage second (StationaryRouting.shiftFamily marks (alignmentOffset x)) x.2 =
      (step stage first second marks x).2 := by
  unfold singleStep step rightOutput
  simp only [shifted_natural]

theorem measurable_singleStep (stage : Fin d) (initial : InitialLayer d) :
    Measurable (fun pair : Inputs d × Marks d => singleStep stage initial pair.2 pair.1) := by
  have h := measurable_fst.comp ((measurable_step stage initial initial).comp
    ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd))
  exact h

def singleInputs (initial : Fin d → InitialLayer d) (external : Ω → Inputs d) :
    (n : ℕ) → History Ω d n → Inputs d
  | 0, source => external source
  | n + 1, pair => if h : n < d then
      singleStep ⟨n, h⟩ (initial ⟨n, h⟩) pair.2 (singleInputs initial external n pair.1)
    else singleInputs initial external n pair.1

theorem measurable_singleInputs (initial : Fin d → InitialLayer d) (external : Ω → Inputs d)
    (hExternal : Measurable external) (n : ℕ) : Measurable (singleInputs initial external n) := by
  induction n with
  | zero => exact hExternal
  | succ n ih =>
    change Measurable (fun pair : History Ω d n × Marks d => if h : n < d then
      singleStep ⟨n, h⟩ (initial ⟨n, h⟩) pair.2 (singleInputs initial external n pair.1)
      else singleInputs initial external n pair.1)
    by_cases hn : n < d
    · simp only [dite_eq_left hn]
      exact (measurable_singleStep ⟨n, hn⟩ (initial ⟨n, hn⟩)).comp
        ((ih.comp measurable_fst).prodMk measurable_snd)
    · simpa only [dite_eq_right hn, Function.comp_def] using ih.comp measurable_fst

/-- The transformed whole history realizes the actual coupled right
network as an ordinary FIFO network with those transformed routing layers. -/
theorem right_inputs_eq (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (n : ℕ) (history : History Ω d n) :
    singleInputs second (fun source => (external source).2) n
        (NestedRoutingLaw.transform (offset first second external) n history) =
      (inputs first second external n history).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < d
    · simp only [singleInputs, inputs, NestedRoutingLaw.transform, dite_eq_left hn]
      rw [ih history.1]
      exact singleStep_right ⟨n, hn⟩ (first ⟨n, hn⟩) (second ⟨n, hn⟩) history.2
        (inputs first second external n history.1)
    · simp only [singleInputs, inputs, NestedRoutingLaw.transform, dite_eq_right hn]
      exact ih history.1

/-- The complete right-input law is the original ordinary FIFO law.
This closes the law identification for recursively aligned choices. -/
theorem right_inputs_law (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) (n : ℕ) :
    (NestedRoutingLaw.law μ p n).map (fun history => (inputs first second external n history).2) =
      (NestedRoutingLaw.law μ p n).map (singleInputs second (fun source => (external source).2) n) := by
  have hMap : (fun history => (inputs first second external n history).2) =
      singleInputs second (fun source => (external source).2) n ∘
        NestedRoutingLaw.transform (offset first second external) n := by
    funext history
    exact (right_inputs_eq first second external n history).symm
  have hRight : Measurable (fun source => (external source).2) :=
    measurable_snd.comp hExternal
  rw [hMap, ← Measure.map_map (measurable_singleInputs second (fun source => (external source).2) hRight n)
    (history_preserving μ p first second external hExternal n).measurable,
    (history_preserving μ p first second external hExternal n).map_eq]
end ButterflyQueues.AdaptiveNetworkRouting
