module
public import ButterflyQueues.SlottedStationaryRecords
public import ButterflyQueues.BoundaryQueueCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedStationarity
open Butterfly SlottedTime SlottedStationaryRecords

def gridShift (c : Clock) (k : ℤ) : ℝ := (k : ℝ) / c.slots

 theorem next_grid_translate (c : Clock) (k : ℤ) (t : ℝ) :
    c.next (t + gridShift c k) = c.next t + gridShift c k := by
  have hn : (c.slots : ℝ) ≠ 0 := ne_of_gt c.slots_pos
  unfold Clock.next Clock.down gridShift
  simp only [mul_add, mul_div_cancel₀ _ hn, Int.floor_add_intCast, Int.cast_add]
  ring

 theorem roundPacket_translate (c : Clock) (input : Bool) (k : ℤ) (packet : LittleLaw.PacketMark) :
    roundPacket c input (MarkedCampbell.translate (gridShift c k) packet) =
      MarkedCampbell.translate (gridShift c k) (roundPacket c input packet) := by
  let h := gridShift c k
  have hb : birth c input (MarkedCampbell.translate h packet) = h + birth c input packet := by
    cases input
    · change c.next (h + packet.1) = h + c.next packet.1
      rw [add_comm h, next_grid_translate]
      exact add_comm _ _
    · rfl
  have hd : endpoint c (MarkedCampbell.translate h packet) = h + endpoint c packet := by
    change c.next (h + packet.1 + (packet.2 : ℝ)) = h + c.next (packet.1 + (packet.2 : ℝ))
    rw [show h + packet.1 + (packet.2 : ℝ) = packet.1 + (packet.2 : ℝ) + h by ring,
      next_grid_translate]
    exact add_comm _ _
  apply Prod.ext
  · exact hb
  · change (endpoint c (MarkedCampbell.translate h packet) - birth c input (MarkedCampbell.translate h packet)).toNNReal =
      (endpoint c packet - birth c input packet).toNNReal
    rw [hb, hd]
    congr 1
    ring

 theorem rounded_translate (c : Clock) (input : Bool) (k : ℤ) (events : Measure LittleLaw.PacketMark) :
    rounded c input (events.map (MarkedCampbell.translate (gridShift c k))) =
      (rounded c input events).map (MarkedCampbell.translate (gridShift c k)) := by
  rw [rounded, Measure.map_map (measurable_roundPacket c input) (MarkedCampbell.measurable_translate _),
    rounded, Measure.map_map (MarkedCampbell.measurable_translate _) (measurable_roundPacket c input)]
  congr 1
  funext packet
  exact roundPacket_translate c input k packet

/-- Joint, rather than marginal, stationarity of every rounded record array
under whole-slot shifts. At the inputs the actual asynchronous births remain. -/
theorem joint_records_stationary {d : ℕ} {rate : NNReal} {p : unitInterval}
    (system : JointStationaryNetwork.StatefulLayer d rate p) (records : StationaryPacketHistory.Marking system)
    (c : Clock) (k : ℤ) :
    IdentDistrib
      (fun sample level q => (rounded c (decide (level = 0)) (records.events sample level q)).map
        (MarkedCampbell.translate (gridShift c k)))
      (fun sample level q => rounded c (decide (level = 0)) (records.events sample level q))
      system.base.measure system.base.measure := by
  let f := fun sample level q => rounded c (decide (level = 0)) (records.events sample level q)
  have hf : Measurable f := measurable_pi_iff.mpr (fun level => measurable_pi_iff.mpr (fun q =>
    (measurable_rounded c _).comp (records.measurable_events level q)))
  have hshift := system.base.input.preserving (gridShift c k)
  have hF : (fun sample level q => (rounded c (decide (level = 0)) (records.events sample level q)).map
      (MarkedCampbell.translate (gridShift c k))) = f ∘ system.base.input.timeShift (gridShift c k) := by
    funext sample level q
    dsimp only [f, Function.comp_apply]
    rw [records.covariance, rounded_translate]
  rw [hF]
  refine ⟨(hf.comp hshift.measurable).aemeasurable, hf.aemeasurable, ?_⟩
  rw [← Measure.map_map hf hshift.measurable, hshift.map_eq]

/-- Conditional on the entire upstream history, the tie order inherited
from pre-rounding times is fixed. Selection and rounding commute exactly. -/
theorem routed_endpoints (c : Clock) (a : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) (i : ℤ) :
    c.next (a (BilateralSelection.index marks port i)) =
      (c.next ∘ a) (BilateralSelection.index marks port i) := rfl

/-- Ground physical unit-service recurrence of a rounded stationary port,
using its actual selected local arrivals and its original service record. -/
theorem routed_service (c : Clock) (a : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (ha : Monotone a) (hs : RoutedFifo.Stable a marks port)
    (hr : BilateralSelection.Recurs marks port) (i : ℤ) :
    c.next (RoutedFifo.selectedDeparture a marks port (i + 1)) =
      max (c.next (a (BilateralSelection.index marks port (i + 1))))
        (c.next (RoutedFifo.selectedDeparture a marks port i)) + 1 :=
  bilateral_fifo_rounding c (fun i => a (BilateralSelection.index marks port i))
    (RoutedFifo.selectedDeparture a marks port)
    (RoutedFifo.selectedDeparture_recursion a marks port ha hs hr) i

/-- Rounding a regular bilateral stream retains multiplicities and its
original index order to resolve simultaneous slot arrivals. -/
def roundStream (c : Clock) (s : TwoSidedMerge.Stream) : TwoSidedMerge.Stream where
  time := c.next ∘ s.time
  ordered := c.next_mono.comp s.ordered
  locallyFinite lo hi := (s.locallyFinite (lo - c.width) hi).subset (by
    intro i h
    constructor
    · have hm := c.next_le_add_width (s.time i)
      have hLo : lo ≤ c.next (s.time i) := h.1
      linarith
    · exact (c.lt_next _).le.trans h.2)
  past t := by
    obtain ⟨i, hi⟩ := s.past (t - c.width)
    exact ⟨i, lt_of_le_of_lt (c.next_le_add_width _) (by linarith)⟩
  future t := by
    obtain ⟨i, hi⟩ := s.future t
    exact ⟨i, hi.trans (c.lt_next _)⟩

 theorem roundStream_points (c : Clock) (s : TwoSidedMerge.Stream) :
    TwoSidedMerge.countingMeasure (roundStream c s) = (TwoSidedMerge.countingMeasure s).map c.next := by
  change (Measure.sum fun i : ℤ => Measure.dirac (c.next (s.time i))) = _
  rw [TwoSidedMerge.countingMeasure, Measure.map_sum (SlottedRoutingLaw.measurable_next c).aemeasurable]
  simp only [Measure.map_dirac' (SlottedRoutingLaw.measurable_next c)]

/-- Actual downstream wiring: the retained chronological merge after rounding
contains exactly both incoming streams, with no extra or omitted packets. -/
theorem roundStream_merge (c : Clock) (left right : TwoSidedMerge.Stream) :
    TwoSidedMerge.countingMeasure (roundStream c (TwoSidedMerge.pointedMerge left right)) =
      TwoSidedMerge.countingMeasure (roundStream c left) +
      TwoSidedMerge.countingMeasure (roundStream c right) := by
  rw [roundStream_points, TwoSidedMerge.countingMeasure_pointedMerge,
    Measure.map_add, roundStream_points, roundStream_points]
  exact SlottedRoutingLaw.measurable_next c

/-- A rounded bilateral queue remains an actual grid-aligned unit-service FIFO
queue. The proof retains service dynamics rather than only marginal counts. -/
def roundQueue (c : Clock) (q : BoundaryQueueCoupling.Queue) : BoundaryQueueCoupling.Queue where
  arrival := roundStream c q.arrival
  departure := roundStream c q.departure
  release i := by
    change c.next (q.arrival.time i) + 1 ≤ c.next (q.departure.time i)
    rw [← c.next_add_one]
    exact c.next_mono (q.release i)
  recursion := bilateral_fifo_rounding c q.arrival.time q.departure.time q.recursion

end ButterflyQueues.SlottedStationarity


