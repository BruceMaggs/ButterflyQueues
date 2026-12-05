module
public import ButterflyQueues.LCFSTermination

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
noncomputable section

namespace ButterflyQueues.BinaryStoppedProcess

variable {X : Type*} [MeasurableSpace X]

def step (terminal : Set X) (choice : X → Bool) (move : Bool → X → X) (x : X) : X := by
  classical
  exact if x ∈ terminal then x else move (choice x) x

def domain (terminal : Set X) (choice : X → Bool) (move : Bool → X → X) : List Bool → Set X
  | [] => terminal
  | b :: rest => {x | x ∉ terminal ∧ choice x = b ∧ move b x ∈ domain terminal choice move rest}

def endpoint (move : Bool → X → X) : List Bool → X → X
  | [], x => x
  | b :: rest, x => endpoint move rest (move b x)

def branch (terminal : Set X) (choice : X → Bool) (move : Bool → X → X) :
    List Bool → Measure X → Measure X
  | [], μ => μ.restrict terminal
  | b :: rest, μ => branch terminal choice move rest
      (((μ.restrict terminalᶜ).restrict {x | choice x = b}).map (move b))

theorem measurable_endpoint (move : Bool → X → X) (hm : ∀ b, Measurable (move b)) (word : List Bool) :
    Measurable (endpoint move word) := by
  induction word with
  | nil => exact measurable_id
  | cons b rest ih => exact ih.comp (hm b)

theorem measurableSet_domain (terminal : Set X) (ht : MeasurableSet terminal)
    (choice : X → Bool) (hc : Measurable choice) (move : Bool → X → X)
    (hm : ∀ b, Measurable (move b)) (word : List Bool) : MeasurableSet (domain terminal choice move word) := by
  induction word with
  | nil => exact ht
  | cons b rest ih =>
    exact ht.compl.inter ((measurableSet_eq_fun hc measurable_const).inter (ih.preimage (hm b)))

theorem branch_eq_map_restrict (terminal : Set X) (ht : MeasurableSet terminal)
    (choice : X → Bool) (hc : Measurable choice) (move : Bool → X → X)
    (hm : ∀ b, Measurable (move b)) (word : List Bool) (μ : Measure X) :
    branch terminal choice move word μ =
      (μ.restrict (domain terminal choice move word)).map (endpoint move word) := by
  induction word generalizing μ with
  | nil => exact Measure.map_id.symm
  | cons b rest ih =>
    rw [branch, ih, Measure.restrict_map (hm b) (measurableSet_domain terminal ht choice hc move hm rest),
      Measure.map_map (measurable_endpoint move hm rest) (hm b),
      Measure.restrict_restrict ((measurableSet_domain terminal ht choice hc move hm rest).preimage (hm b)),
      Measure.restrict_restrict
        (((measurableSet_domain terminal ht choice hc move hm rest).preimage (hm b)).inter
          (measurableSet_eq_fun hc measurable_const))]
    have hSet : (move b ⁻¹' domain terminal choice move rest ∩ {x | choice x = b}) ∩ terminalᶜ =
        domain terminal choice move (b :: rest) := by
      ext x
      simp only [domain, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff]
      tauto
    rw [hSet]
    rfl

theorem domain_disjoint (terminal : Set X) (choice : X → Bool) (move : Bool → X → X) :
    Pairwise (fun left right : List Bool => Disjoint (domain terminal choice move left) (domain terminal choice move right)) := by
  intro left
  induction left with
  | nil =>
    intro right hNe
    cases right with
    | nil => exact False.elim (hNe rfl)
    | cons b rest => exact Set.disjoint_left.mpr (fun x hx hy => hy.1 hx)
  | cons b rest ih =>
    intro right hNe
    cases right with
    | nil => exact Set.disjoint_left.mpr (fun x hx hy => hx.1 hy)
    | cons c tail =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      by_cases hbc : b = c
      · subst c
        have hRest : rest ≠ tail := fun h => hNe (congrArg (List.cons b) h)
        exact Set.disjoint_left.mp (ih hRest) hx.2.2 hy.2.2
      · exact hbc (hx.2.1.symm.trans hy.2.1)

theorem step_eq (terminal : Set X) (choice : X → Bool) (move : Bool → X → X)
    {x : X} {b : Bool} (ht : x ∉ terminal) (hb : choice x = b) :
    step terminal choice move x = move b x := by
  simp only [step, ht, ↓reduceIte, hb]

theorem domain_first_return (terminal : Set X) (choice : X → Bool) (move : Bool → X → X)
    (word : List Bool) {x : X} (hx : x ∈ domain terminal choice move word) :
    (step terminal choice move)^[word.length] x ∈ terminal ∧
      ∀ n < word.length, (step terminal choice move)^[n] x ∉ terminal := by
  induction word generalizing x with
  | nil => exact ⟨hx, by simp⟩
  | cons b rest ih =>
    have hStep := step_eq terminal choice move hx.1 hx.2.1
    have hRest := ih hx.2.2
    constructor
    · simpa only [List.length_cons, Function.iterate_succ_apply, hStep] using hRest.1
    · intro n hn
      cases n with
      | zero => exact hx.1
      | succ n =>
        rw [Function.iterate_succ_apply, hStep]
        exact hRest.2 n (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hn)

theorem endpoint_eq_iterate (terminal : Set X) (choice : X → Bool) (move : Bool → X → X)
    (word : List Bool) {x : X} (hx : x ∈ domain terminal choice move word) :
    endpoint move word x = (step terminal choice move)^[word.length] x := by
  induction word generalizing x with
  | nil => rfl
  | cons b rest ih =>
    rw [endpoint, ih hx.2.2, List.length_cons, Function.iterate_succ_apply,
      step_eq terminal choice move hx.1 hx.2.1]

theorem exists_domain_iff (terminal : Set X) (choice : X → Bool) (move : Bool → X → X) (x : X) :
    (∃ word : List Bool, x ∈ domain terminal choice move word) ↔
      ∃ n : ℕ, (step terminal choice move)^[n] x ∈ terminal := by
  constructor
  · rintro ⟨word, hw⟩
    exact ⟨word.length, (domain_first_return terminal choice move word hw).1⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero => exact ⟨[], hn⟩
    | succ n ih =>
      by_cases ht : x ∈ terminal
      · exact ⟨[], ht⟩
      · have hStep : step terminal choice move x = move (choice x) x := step_eq terminal choice move ht rfl
        rw [Function.iterate_succ_apply, hStep] at hn
        obtain ⟨word, hw⟩ := ih (move (choice x) x) hn
        exact ⟨choice x :: word, ht, rfl, hw⟩

/-- The operational finite-branch semantics equals an actual stopped
pushforward whenever the branches cover almost every source sample and
the stopped observable agrees with each finite endpoint on its branch. -/
theorem sum_branches_eq_stopped_map (terminal : Set X) (ht : MeasurableSet terminal)
    (choice : X → Bool) (hc : Measurable choice) (move : Bool → X → X) (hm : ∀ b, Measurable (move b))
    (μ : Measure X) (stopped : X → X) (hs : Measurable stopped)
    (hTerminates : ∀ᵐ x ∂μ, ∃ n : ℕ, (step terminal choice move)^[n] x ∈ terminal)
    (hAgree : ∀ word : List Bool, ∀ x ∈ domain terminal choice move word, stopped x = endpoint move word x) :
    Measure.sum (fun word : List Bool => branch terminal choice move word μ) = μ.map stopped := by
  have hDomain (word : List Bool) := measurableSet_domain terminal ht choice hc move hm word
  have hMap (word : List Bool) : branch terminal choice move word μ =
      (μ.restrict (domain terminal choice move word)).map stopped := by
    rw [branch_eq_map_restrict terminal ht choice hc move hm word μ]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (hDomain word)] with x hx
    exact (hAgree word x hx).symm
  have hCover : ∀ᵐ x ∂μ, x ∈ ⋃ word : List Bool, domain terminal choice move word := by
    filter_upwards [hTerminates] with x hx
    obtain ⟨word, hw⟩ := (exists_domain_iff terminal choice move x).mpr hx
    exact Set.mem_iUnion.mpr ⟨word, hw⟩
  calc
    _ = Measure.sum (fun word : List Bool => (μ.restrict (domain terminal choice move word)).map stopped) :=
      congrArg Measure.sum (funext hMap)
    _ = (Measure.sum (fun word : List Bool => μ.restrict (domain terminal choice move word))).map stopped :=
      (Measure.map_sum hs.aemeasurable).symm
    _ = _ := by
      rw [← Measure.restrict_iUnion (domain_disjoint terminal choice move) hDomain,
        Measure.restrict_eq_self_of_ae_mem hCover]

end ButterflyQueues.BinaryStoppedProcess
