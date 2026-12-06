module
public import ButterflyQueues.PSVirtualEvolution
public import ButterflyQueues.PSArrivalReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualSchedule
open PSServiceDynamics PSVirtualEvolution

def epochs (born : List NNReal) : List NNReal → List NNReal
  | [] => []
  | t :: rest => clock born t :: epochs (born ++ [t]) rest

theorem clock_arrival (born : List NNReal) (t : NNReal) : clock (born ++ [t]) t = clock born t := by
  simp [clock]

theorem serve_until {born : List NNReal} (ho : born.Pairwise (· ≤ ·)) (s t : NNReal)
    (hb : ∀ b ∈ born, b ≤ s) (hst : s ≤ t) :
    serve (clock born t - clock born s) (serve 0 (residuals born s)) = serve 0 (residuals born t) := by
  have he := serve_interval ho s (t - s) hb
  rwa [add_tsub_cancel_of_le hst] at he

theorem arrive_until {born : List NNReal} (ho : born.Pairwise (· ≤ ·)) (s t : NNReal)
    (hb : ∀ b ∈ born, b ≤ s) (hst : s ≤ t) :
    arrive (clock born t - clock born s) (serve 0 (residuals born s)) =
      serve 0 (residuals (born ++ [t]) t) := by
  have he := arrival_interval ho s (t - s) hb
  rwa [add_tsub_cancel_of_le hst] at he

/-- The complete chronological arrival-driven PS evaluator agrees with
the virtual construction for every finite ordered arrival schedule. -/
theorem driven_epochs (arrivals : List NNReal) (born : List NNReal) (s endpoint : NNReal)
    (hBorn : born.Pairwise (· ≤ ·)) (hArrivals : arrivals.Pairwise (· ≤ ·))
    (hPast : ∀ b ∈ born, b ≤ s) (hFuture : ∀ a ∈ arrivals, s ≤ a)
    (hEnd : s ≤ endpoint) (hEndArrivals : ∀ a ∈ arrivals, a ≤ endpoint) :
    PSArrivalReplay.driven (clock born s) (serve 0 (residuals born s)) (epochs born arrivals)
      (clock (born ++ arrivals) endpoint) = serve 0 (residuals (born ++ arrivals) endpoint) := by
  induction arrivals generalizing born s with
  | nil =>
      simp only [epochs, List.append_nil, PSArrivalReplay.driven]
      exact serve_until hBorn s endpoint hPast hEnd
  | cons t rest ih =>
      have hst := hFuture t (by simp)
      have htEnd := hEndArrivals t (by simp)
      have hbNew : (born ++ [t]).Pairwise (· ≤ ·) := by
        apply List.pairwise_append.mpr
        refine ⟨hBorn, by simp, ?_⟩
        intro b hb a ha
        have ha' : a = t := by simpa using ha
        subst a
        exact (hPast b hb).trans hst
      have hpNew : ∀ b ∈ born ++ [t], b ≤ t := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact (hPast b hb).trans hst
        · have he : b = t := by simpa using hb
          exact he.le
      have hfNew : ∀ a ∈ rest, t ≤ a := (List.pairwise_cons.mp hArrivals).1
      have heNew : ∀ a ∈ rest, a ≤ endpoint := fun a ha => hEndArrivals a (by simp [ha])
      have ih' := ih (born ++ [t]) t hbNew (List.pairwise_cons.mp hArrivals).2 hpNew hfNew htEnd heNew
      simp only [epochs, PSArrivalReplay.driven]
      rw [arrive_until hBorn s t hPast hst]
      rw [clock_arrival] at ih'
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih'
end ButterflyQueues.PSVirtualSchedule