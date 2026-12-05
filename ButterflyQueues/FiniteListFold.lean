module
public import ButterflyQueues.FinitePointDecoder

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.FiniteListFold
variable {A B : Type*} [MeasurableSpace A] [Inhabited A] [MeasurableSpace B]

def steps (f : B → A → B) : ℕ → B → List A → B
  | 0, initial, _ => initial
  | n + 1, initial, list => if list.length = 0 then initial else
      steps f n (f initial (list[0]?.getD default)) (list.drop 1)

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem steps_eq_fold (f : B → A → B) (n : ℕ) (initial : B) (list : List A) (h : list.length ≤ n) :
    steps f n initial list = list.foldl f initial := by
  induction n generalizing initial list with
  | zero =>
    have hNil : list = [] := List.length_eq_zero_iff.mp (by omega)
    subst list
    rfl
  | succ n ih =>
    cases list with
    | nil => simp [steps]
    | cons a rest =>
      simp only [steps, List.length_cons, Nat.succ_ne_zero, List.getElem?_cons_zero,
        Option.getD_some, List.drop_succ_cons, List.drop_zero, List.foldl_cons]
      exact ih _ _ (by simpa only [List.length_cons, Nat.add_le_add_iff_right] using h)

theorem measurable_steps (f : B → A → B) (hf : Measurable (fun p : B × A => f p.1 p.2)) (n : ℕ) :
    Measurable (fun p : B × List A => steps f n p.1 p.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hHead := (FiniteListSpace.measurable_getD 0).comp (measurable_snd : Measurable (Prod.snd : B × List A → List A))
    have hNext := hf.comp (measurable_fst.prodMk hHead)
    have hTail := (FiniteListSpace.measurable_drop 1).comp (measurable_snd : Measurable (Prod.snd : B × List A → List A))
    exact Measurable.ite (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_snd) measurable_const)
      measurable_fst (ih.comp (hNext.prodMk hTail))

/-- Finite left folds are measurable for the project's coded finite-list
space, even when the list length varies with the sample. -/
theorem measurable_fold (f : B → A → B) (hf : Measurable (fun p : B × A => f p.1 p.2)) :
    Measurable (fun p : B × List A => p.2.foldl f p.1) := by
  have h := FiniteListSpace.measurable_eval
    (fun (p : B × List A) n => steps f n p.1 p.2) (fun n => measurable_steps f hf n)
    (fun p => p.2.length) (FiniteListSpace.measurable_length.comp measurable_snd)
  have hEq : (fun p : B × List A => steps f p.2.length p.1 p.2) =
      (fun p => p.2.foldl f p.1) := funext (fun p => steps_eq_fold f _ _ _ le_rfl)
  rwa [hEq] at h

end ButterflyQueues.FiniteListFold
