module
public import ButterflyQueues.PSVirtualEvolution
public import ButterflyQueues.LCFSChildRelabel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualTraceClock
open PSVirtualEvolution

theorem clock_append (a b : List NNReal) (t : NNReal) : clock (a ++ b) t = clock a t + clock b t := by
  simp [clock, List.map_append, List.sum_append]

theorem clock_monotone (born : List NNReal) : Monotone (clock born) := by
  intro s t hst
  unfold clock
  apply List.sum_le_sum
  intro b hb
  exact min_le_min_left 1 (tsub_le_tsub_right hst b)

theorem clock_future_zero (future : List NNReal) (t : NNReal) (hf : ∀ b ∈ future, t ≤ b) : clock future t = 0 := by
  unfold clock
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  rw [tsub_eq_zero_of_le (hf b hb), min_eq_right (zero_le_one : (0 : NNReal) ≤ 1)]

theorem clock_prefix (born future : List NNReal) (t u : NNReal)
    (hf : ∀ b ∈ future, t ≤ b) (hu : u ≤ t) : clock (born ++ future) u = clock born u := by
  rw [clock_append, clock_future_zero future u (fun b hb => hu.trans (hf b hb)), add_zero]

theorem counting_append {E : Type*} [MeasurableSpace E] [Inhabited E] (a b : List E) :
    FiniteCounting.counting (a ++ b) = FiniteCounting.counting a + FiniteCounting.counting b := by
  induction a with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons x a ih => simp only [List.cons_append, LCFSChildRelabel.counting_cons, ih, add_assoc]

def events (f : NNReal → NNReal) (born : List NNReal) (s t : NNReal) : Measure NNReal :=
  FiniteCounting.counting ((born.filter (fun b => s < b + 1 ∧ b + 1 ≤ t)).map (fun b => f (b + 1)))

theorem events_nil (f : NNReal → NNReal) (s t : NNReal) : events f [] s t = 0 := LCFSChildRelabel.counting_nil

theorem events_cons (f : NNReal → NNReal) (b : NNReal) (born : List NNReal) (s t : NNReal) :
    events f (b :: born) s t = if s < b + 1 ∧ b + 1 ≤ t then
      Measure.dirac (f (b + 1)) + events f born s t else events f born s t := by
  classical
  unfold events
  by_cases h : s < b + 1 ∧ b + 1 ≤ t <;> simp [h, LCFSChildRelabel.counting_cons]

theorem events_append (f : NNReal → NNReal) (a b : List NNReal) (s t : NNReal) :
    events f (a ++ b) s t = events f a s t + events f b s t := by
  rw [events, List.filter_append, List.map_append, counting_append]
  rfl

/-- Completion measures add across adjacent virtual intervals. -/
theorem events_split (f : NNReal → NNReal) (born : List NNReal) (s t u : NNReal)
    (hst : s ≤ t) (htu : t ≤ u) : events f born s t + events f born t u = events f born s u := by
  classical
  induction born with
  | nil => simp only [events_nil, add_zero]
  | cons b born ih =>
      by_cases hs : s < b + 1
      · by_cases ht : b + 1 ≤ t
        · have hu : b + 1 ≤ u := ht.trans htu
          have hn : ¬t < b + 1 := not_lt.mpr ht
          simpa only [events_cons, hs, ht, hu, hn, and_self, and_true, false_and, ite_true, ite_false, add_assoc] using
            congrArg (fun μ => Measure.dirac (f (b + 1)) + μ) ih
        · have hl : t < b + 1 := lt_of_not_ge ht
          by_cases hu : b + 1 ≤ u
          · simpa only [events_cons, hs, ht, hu, hl, and_self, and_true, and_false, ite_true, ite_false,
              add_assoc, add_comm, add_left_comm] using congrArg (fun μ => Measure.dirac (f (b + 1)) + μ) ih
          · simpa only [events_cons, hs, ht, hu, hl, and_self, and_true, and_false, ite_true, ite_false] using ih
      · have hn : ¬t < b + 1 := fun h => hs (hst.trans_lt h)
        simpa only [events_cons, hs, hn, false_and, ite_false] using ih

theorem events_future_zero (f : NNReal → NNReal) (born : List NNReal) (s t : NNReal)
    (hb : ∀ b ∈ born, t ≤ b) : events f born s t = 0 := by
  unfold events
  have he : born.filter (fun b => s < b + 1 ∧ b + 1 ≤ t) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b h
    have hh := hb b h
    have hn : ¬b + 1 ≤ t := not_le.mpr (hh.trans_lt (lt_add_of_pos_right b zero_lt_one))
    simp [hn]
  rw [he]
  exact LCFSChildRelabel.counting_nil

theorem events_prefix (born future : List NNReal) (s t : NNReal) (hf : ∀ b ∈ future, t ≤ b) :
    events (clock (born ++ future)) (born ++ future) s t = events (clock born) born s t := by
  rw [events_append, events_future_zero _ future s t hf, add_zero]
  unfold events
  congr 1
  apply List.map_congr_left
  intro b hb
  have ht : b + 1 ≤ t := (of_decide_eq_true (List.mem_filter.mp hb).2).2
  exact clock_prefix born future t (b + 1) hf ht
end ButterflyQueues.PSVirtualTraceClock