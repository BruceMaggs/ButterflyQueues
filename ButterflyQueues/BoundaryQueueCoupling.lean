module
public import ButterflyQueues.FiniteArrivalPrefix
public import ButterflyQueues.RoutedQueueRestriction

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace ButterflyQueues.BoundaryQueueCoupling
open TailCoupling RoutedQueueRestriction

/-- A regular, all-time unit-service FIFO trajectory. -/
structure Queue where
  arrival : TwoSidedMerge.Stream
  departure : TwoSidedMerge.Stream
  release : ∀ i, arrival.time i + 1 ≤ departure.time i
  recursion : ∀ i, departure.time (i + 1) =
    max (arrival.time (i + 1)) (departure.time i) + 1

theorem compare (reference : Queue) (a : ℕ → ℝ) (initial : InitialQueue)
    (mean : ℝ) (hLoad : 1 < mean)
    (hEquivalent : Equivalent a (positive reference.arrival))
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    Equivalent (output initial a) (positive reference.departure) ∧
      (∀ᶠ t : ℝ in atTop, queueWorkload a initial.clearance t =
        bilateralWorkload reference.arrival.time reference.departure.time t) := by
  let initialRef := initialAtZero reference.arrival reference.departure reference.release
  have hOutput : output initialRef (positive reference.arrival) = positive reference.departure :=
    funext (output_initialAtZero reference.arrival reference.departure reference.release reference.recursion)
  constructor
  · rw [← hOutput]
    exact equivalent_trans (prepend_equivalent _ _)
      (equivalent_trans (fifo_equivalent a _ initial.clearance initialRef.clearance mean
        hEquivalent hLoad hMean) (equivalent_symm (prepend_equivalent _ _)))
  · have hCouple := queueWorkload_eventually_eq a (positive reference.arrival)
      initial.clearance initialRef.clearance mean hEquivalent hLoad hMean
    filter_upwards [hCouple, eventually_ge_atTop (0 : ℝ)] with t ht hNonneg
    exact ht.trans (finite_workload_eq_bilateral reference.arrival reference.departure.time
      reference.departure.ordered reference.recursion t hNonneg)

def translateStream (a : TwoSidedMerge.Stream) (h : ℝ) : TwoSidedMerge.Stream where
  time i := a.time i + h
  ordered := by intro i j hij; dsimp; linarith [a.ordered hij]
  locallyFinite lo hi := by
    apply (a.locallyFinite (lo - h) (hi - h)).subset
    intro i hi
    constructor <;> linarith [hi.1, hi.2]
  past t := by obtain ⟨i, hi⟩ := a.past (t - h); exact ⟨i, by linarith⟩
  future t := by obtain ⟨i, hi⟩ := a.future (t - h); exact ⟨i, by linarith⟩

/-- Once unit jobs leave one unit-speed FIFO queue, the next queue on
their fixed path serves each immediately in the stationary trajectory. -/
def afterSeparated (a : TwoSidedMerge.Stream) (hSep : TwoSidedMerge.Separated a.time) : Queue where
  arrival := a
  departure := translateStream a 1
  release _ := le_rfl
  recursion i := by
    change a.time (i + 1) + 1 = max (a.time (i + 1)) (a.time i + 1) + 1
    rw [max_eq_left (hSep i)]

theorem insert_initial_compare (reference : Queue) (a : ℕ → ℝ)
    (initial inactive : InitialQueue) (mean : ℝ) (hLoad : 1 < mean)
    (hEquivalent : Equivalent a (positive reference.arrival))
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    Equivalent (output initial (FiniteArrivalPrefix.initialArrivals inactive a))
      (positive reference.departure) ∧
      (∀ᶠ t : ℝ in atTop,
        queueWorkload (FiniteArrivalPrefix.initialArrivals inactive a) initial.clearance t =
          bilateralWorkload reference.arrival.time reference.departure.time t) := by
  apply compare reference _ initial mean hLoad
  · exact equivalent_trans (FiniteArrivalPrefix.prefix_equivalent _ _ _) hEquivalent
  · exact FiniteArrivalPrefix.prefix_average _ _ _ mean hMean

theorem inactive_eventually_zero (initial : InitialQueue) :
    ∀ᶠ t : ℝ in atTop, ENNReal.ofReal (initial.clearance - t) = 0 := by
  filter_upwards [eventually_ge_atTop initial.clearance] with t ht
  exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr ht)

end ButterflyQueues.BoundaryQueueCoupling
