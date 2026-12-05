module
public import ButterflyQueues.StationaryRouting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ButterflyQueues.NestedRoutingLaw

abbrev Marks (ι : Type*) := ι → ℤ → Bool

/-- The entire upstream source followed by successively revealed fresh
local-arrival routing layers. Earlier routing choices remain in the history. -/
def History (Ω ι : Type) : ℕ → Type
  | 0 => Ω
  | n + 1 => History Ω ι n × Marks ι

instance historyMeasurableSpace (Ω ι : Type) [MeasurableSpace Ω] :
    (n : ℕ) → MeasurableSpace (History Ω ι n)
  | 0 => inferInstanceAs (MeasurableSpace Ω)
  | n + 1 => @Prod.instMeasurableSpace _ _ (historyMeasurableSpace Ω ι n) inferInstance

variable {Ω ι : Type} [MeasurableSpace Ω]

def law (μ : Measure Ω) (p : unitInterval) : (n : ℕ) → Measure (History Ω ι n)
  | 0 => μ
  | n + 1 => (law μ p n).prod (QueueInput.routingInputLaw ι p)

instance law_probability (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval) (n : ℕ) :
    IsProbabilityMeasure (law (ι := ι) μ p n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ n ih =>
    have := ih
    change IsProbabilityMeasure ((law (ι := ι) μ p n).prod (QueueInput.routingInputLaw ι p))
    infer_instance

/-- The shift at a layer may depend on the full original past, including
all earlier routing decisions, but never on that layer's fresh decisions. -/
def transform (offset : (n : ℕ) → History Ω ι n → ι → ℤ) :
    (n : ℕ) → History Ω ι n → History Ω ι n
  | 0, source => source
  | n + 1, pair => (transform offset n pair.1, StationaryRouting.shiftFamily pair.2 (offset n pair.1))

/-- All successively aligned routing layers jointly retain their full
original product law, independently of the complete upstream source. -/
theorem transform_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (offset : (n : ℕ) → History Ω ι n → ι → ℤ)
    (hOffset : ∀ n v, Measurable (fun history => offset n history v)) (n : ℕ) :
    MeasurePreserving (transform offset n) (law μ p n) (law μ p n) := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih =>
    exact ih.skew_product (StationaryRouting.measurable_random_shiftFamily (offset n) (hOffset n))
      (Eventually.of_forall (fun history => (StationaryRouting.shiftFamily_preserving ι p (offset n history)).map_eq))

def source : (n : ℕ) → History Ω ι n → Ω
  | 0, x => x
  | n + 1, pair => source n pair.1

theorem source_transform (offset : (n : ℕ) → History Ω ι n → ι → ℤ) (n : ℕ)
    (x : History Ω ι n) : source n (transform offset n x) = source n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1
end ButterflyQueues.NestedRoutingLaw
