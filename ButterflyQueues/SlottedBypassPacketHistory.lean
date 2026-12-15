module
public import ButterflyQueues.SlottedBypassLayer
public import ButterflyQueues.BypassPacketHistory
public import ButterflyQueues.SlottedBypassPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedBypassPacketHistory
open Butterfly SlottedTime SlottedBypassRounding SlottedBilateralAlignment SlottedBypassLayer StationaryPacketHistory
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

def lifetime (c : Clock) (birth : ℝ) (packet : LittleLaw.PacketMark) : LittleLaw.PacketMark :=
  (birth, (upper c (packet.1 + (packet.2 : ℝ)) - birth).toNNReal)

theorem lifetime_envelope (c : Clock) {phase : ℝ} (hp : 0 ≤ phase) (hp' : phase < c.width)
    (birth : ℝ) (packet : LittleLaw.PacketMark) (hBirth : upper c birth = upper c packet.1) :
    LittleLaw.presentAt phase (lifetime c birth packet) ≤ SlottedMarkedPopulation.inputPresence c.width packet := by
  by_cases h : birth ≤ upper c (packet.1 + (packet.2 : ℝ))
  · have he : birth + ((upper c (packet.1 + (packet.2 : ℝ)) - birth).toNNReal : ℝ) =
        upper c (packet.1 + (packet.2 : ℝ)) := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr h)]; ring
    simpa only [LittleLaw.presentAt, lifetime, Set.indicator_apply, Set.mem_Ico, he] using
      SlottedBypassPopulation.presence_envelope c hp hp' packet birth hBirth
  · have he : (upper c (packet.1 + (packet.2 : ℝ)) - birth).toNNReal = 0 :=
      Real.toNNReal_eq_zero.mpr (by linarith)
    simp [LittleLaw.presentAt, lifetime, he]

def packets {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (port : Bool)
    (sample : StationaryButterflyStep.Sample d old.Sample) (v : Address d) (i : ℤ) : Unit ⊕ LittleLaw.PacketMark :=
  if sample.2 v i = port then Sum.inr
    (if port then lifetime c ((arrivals C stage sample.1 v).time i)
      ((StationaryButterflyStep.merged old.input stage sample.1 v).time i,
        StationaryButterflyStep.duration old.input stage true sample v i)
    else ((arrivals C stage sample.1 v).time i, 0)) else Sum.inl ()

theorem measurable_packets {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (port : Bool) (v : Address d) (i : ℤ) :
    Measurable (fun sample => packets C stage port sample v i) := by
  have ha : Measurable (fun sample : StationaryButterflyStep.Sample d old.Sample => (arrivals C stage sample.1 v).time i) :=
    (measurable_arrivals C stage v i).comp measurable_fst
  have hb : Measurable (fun sample : StationaryButterflyStep.Sample d old.Sample => (StationaryButterflyStep.merged old.input stage sample.1 v).time i) :=
    (StationaryButterflyStep.measurable_merged old.input stage v i).comp measurable_fst
  have hd := StationaryButterflyStep.measurable_duration old.input stage true v i
  apply Measurable.ite
    ((measurableSet_singleton port).preimage ((measurable_pi_apply i).comp ((measurable_pi_apply v).comp measurable_snd)))
  · apply measurable_inr.comp
    cases port
    · exact ha.prodMk measurable_const
    · exact ha.prodMk ((((measurable_upper c).comp
        (hb.add (measurable_coe_nnreal_real.comp hd))).sub ha).real_toNNReal)
  · exact measurable_const

def events {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (sample : StationaryButterflyStep.Sample d old.Sample)
    (v : Address d) (port : Bool) : Measure LittleLaw.PacketMark :=
  MarkedCampbell.countingMeasure (packets C stage port sample v)

theorem measurable_events {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (v : Address d) (port : Bool) :
    Measurable (fun sample => events C stage sample v port) :=
  MarkedCampbell.measurable_countingMeasure _ (measurable_packets C stage port v)

theorem packets_covariance {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (port : Bool) (k : ℤ)
    (sample : StationaryButterflyStep.Sample d old.Sample) (v : Address d) (i : ℤ) :
    packets C stage port (StationaryButterflyStep.timeShift old.input stage ((k : ℝ) / c.slots) sample) v i =
      Sum.map id (MarkedCampbell.translate ((k : ℝ) / c.slots))
        (packets C stage port sample v
          (StationaryButterflyStep.relabel (StationaryButterflyStep.offset old.input stage ((k : ℝ) / c.slots) sample.1 v) i)) := by
  let h : ℝ := (k : ℝ) / c.slots
  have hr : StationaryButterflyStep.relabel (StationaryButterflyStep.offset old.input stage h sample.1 v) i =
      i + StationaryButterflyStep.offset old.input stage h sample.1 v := rfl
  have hm : (StationaryButterflyStep.timeShift old.input stage h sample).2 v i =
      sample.2 v (i + StationaryButterflyStep.offset old.input stage h sample.1 v) := rfl
  change packets C stage port (StationaryButterflyStep.timeShift old.input stage h sample) v i =
    Sum.map id (MarkedCampbell.translate h) (packets C stage port sample v
      (StationaryButterflyStep.relabel (StationaryButterflyStep.offset old.input stage h sample.1 v) i))
  simp only [packets, hr, hm]
  by_cases hi : sample.2 v (i + StationaryButterflyStep.offset old.input stage h sample.1 v) = port
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [Sum.map_inr]
    apply congrArg Sum.inr
    cases port
    · simp only [Bool.false_eq_true, ite_false]
      change ((arrivals C stage (old.input.timeShift h sample.1) v).time i, (0 : NNReal)) = _
      rw [arrivals_covariance]
      simp [MarkedCampbell.translate, h, add_comm]
    · simp only [ite_true]
      apply Prod.ext
      · change (arrivals C stage (old.input.timeShift h sample.1) v).time i = _
        rw [arrivals_covariance]
        exact add_comm _ _
      · dsimp only [lifetime, MarkedCampbell.translate, Prod.fst, Prod.snd]
        change (upper c ((StationaryButterflyStep.merged old.input stage (old.input.timeShift h sample.1) v).time i +
          (StationaryButterflyStep.duration old.input stage true (StationaryButterflyStep.timeShift old.input stage h sample) v i : ℝ)) -
          (arrivals C stage (old.input.timeShift h sample.1) v).time i).toNNReal = _
        rw [StationaryButterflyStep.merged_covariance, StationaryButterflyStep.duration_covariance,
          arrivals_covariance]
        have he : ∀ a b : ℝ, a + h + b = a + b + h := by intros; ring
        rw [he, upper_grid_translate]
        congr 1
        ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    rfl

theorem events_covariance {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (port : Bool) (k : ℤ)
    (sample : StationaryButterflyStep.Sample d old.Sample) (v : Address d) :
    events C stage (StationaryButterflyStep.timeShift old.input stage ((k : ℝ) / c.slots) sample) v port =
      (events C stage sample v port).map (MarkedCampbell.translate ((k : ℝ) / c.slots)) := by
  unfold events
  rw [funext (packets_covariance C stage port k sample v)]
  exact MarkedCampbell.countingMeasure_translate_relabel _ _ _

theorem local_envelope {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (sample : StationaryButterflyStep.Sample d old.Sample)
    (v : Address d) {phase : ℝ} (hp : 0 ≤ phase) (hp' : phase < c.width) :
    population (events C stage sample v true) phase ≤
      ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet
        ∂BypassPacketHistory.localEvents old.input stage sample v true := by
  rw [population, events, MarkedCampbell.lintegral_countingMeasure _ _ (measurable_presence phase)]
  change _ ≤ ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet
    ∂StationaryButterflyStep.snapshot old.input stage sample v true
  rw [StationaryButterflyStep.snapshot, MarkedCampbell.lintegral_countingMeasure _ _
    (SlottedMarkedPopulation.measurable_inputPresence c.width)]
  apply tsum_le_tsum
  intro i
  by_cases hi : sample.2 v i = true
  · simp only [packets, StationaryButterflyStep.packets, hi, ite_true, Sum.elim_inr]
    exact lifetime_envelope c hp hp' _ _ (arrivals_upper C stage sample.1 v i)
  · simp [packets, StationaryButterflyStep.packets, hi]

/-- The records are the lifetimes of the physical selected FIFO queue,
not merely a population envelope with the right first moment. -/
theorem selected_lifetimes {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (sample : BypassStationaryLayer.GoodSample old.input stage)
    (v : Address d) :
    MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets
      (fun i => (arrivals C stage sample.val.1 v).time (BilateralSelection.index (sample.val.2 v) true i))
      (nextOutput C stage sample v true).time) = events C stage sample.val v true := by
  unfold MarkedCampbell.countingMeasure
  trans Measure.sum (fun i : ℤ => if sample.val.2 v i = true then
    MarkedCampbell.eventMeasure (Sum.inr ((arrivals C stage sample.val.1 v).time i,
      (upper c (RoutedFifo.departure (StationaryButterflyStep.merged old.input stage sample.val.1 v).time
        (sample.val.2 v) true i) - (arrivals C stage sample.val.1 v).time i).toNNReal)) else 0)
  · exact BilateralSelection.sum_selected _ _ (sample.property.1 v true)
      (fun i => MarkedCampbell.eventMeasure (Sum.inr ((arrivals C stage sample.val.1 v).time i,
        (upper c (RoutedFifo.departure (StationaryButterflyStep.merged old.input stage sample.val.1 v).time
          (sample.val.2 v) true i) - (arrivals C stage sample.val.1 v).time i).toNNReal)))
  · change _ = Measure.sum (fun i => MarkedCampbell.eventMeasure (packets C stage true sample.val v i))
    congr 1
    funext i
    by_cases hi : sample.val.2 v i = true
    · simp only [packets, hi, ite_true]
      have hw := Loynes.backwardWorkload_nonneg _ i (sample.property.2 v i)
      change 0 ≤ StationaryButterflyStep.waiting old.input stage true sample.val v i at hw
      have he : ((StationaryButterflyStep.duration old.input stage true sample.val v i : NNReal) : ℝ) =
          StationaryButterflyStep.waiting old.input stage true sample.val v i + 1 :=
        Real.coe_toNNReal _ (by linarith)
      simp only [lifetime, he]
      congr 4
      congr 1
      congr 1
      change _ + _ + 1 = _ + (_ + 1)
      ring_nf
      rfl
    · simp [packets, hi, MarkedCampbell.eventMeasure]

structure QueueRealization (c : Clock) (records : Measure LittleLaw.PacketMark) where
  arrival : TwoSidedMerge.Stream
  departure : TwoSidedMerge.Stream
  aligned : ∀ i, upper c (departure.time i) = departure.time i
  release : ∀ i, arrival.time i + 1 ≤ departure.time i
  recursion : ∀ i, departure.time (i + 1) = max (upper c (arrival.time (i + 1))) (departure.time i) + 1
  records_eq : MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets arrival.time departure.time) = records

def localRealization {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (sample : BypassStationaryLayer.GoodSample old.input stage)
    (v : Address d) : QueueRealization c (events C stage sample.val v true) where
  arrival := BilateralSelection.selectedStream (arrivals C stage sample.val.1 v) (sample.val.2 v) true (sample.property.1 v true)
  departure := nextOutput C stage sample v true
  aligned _ := upper_idempotent c _
  recursion := diagonal_recursion C stage sample v
  release i := by
    have hRec := diagonal_recursion C stage sample v (i - 1)
    rw [sub_add_cancel] at hRec
    rw [hRec]
    exact add_le_add ((le_upper c _).trans (le_max_left _ _)) le_rfl
  records_eq := selected_lifetimes C stage sample v

structure History (c : Clock) (system : JointStationaryNetwork.StatefulLayer d rate p)
    (original : StationaryPacketHistory.Marking system) where
  coupling : Coupling c system.base
  records : system.base.Sample → ℕ → (Address d × Bool) → Measure LittleLaw.PacketMark
  measurable_records : ∀ level q, Measurable (fun sample => records sample level q)
  covariance : ∀ (k : ℤ) sample level q,
    records (system.base.input.timeShift ((k : ℝ) / c.slots) sample) level q =
      (records sample level q).map (MarkedCampbell.translate ((k : ℝ) / c.slots))
  realized : ∀ sample level, level < system.length → ∀ v,
    Nonempty (QueueRealization c (records sample level (v, true)))
  envelope : ∀ {phase : ℝ}, 0 ≤ phase → phase < c.width → ∀ sample level, level < system.length → ∀ v,
    population (records sample level (v, true)) phase ≤
      ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet ∂original.events sample level (v, true)

def source (c : Clock) (old : StationaryLayerClosure.Layer d rate p) :
    History c (BypassJointStationaryNetwork.source old) (BypassPacketHistory.source old) where
  coupling := boundary c old
  records _ _ _ := 0
  measurable_records _ _ := measurable_const
  covariance _ _ _ _ := (Measure.map_zero _).symm
  realized _ _ he := by cases he
  envelope _ _ _ _ he := by cases he

def next {c : Clock} {old : JointStationaryNetwork.StatefulLayer d rate p}
    {original : StationaryPacketHistory.Marking old} (H : History c old original)
    (stage : Fin d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    History c (BypassJointStationaryNetwork.next hr hp hp' hLoad old stage)
      (BypassPacketHistory.next hr hp hp' hLoad old original stage) where
  coupling := SlottedBypassLayer.next H.coupling stage hr hp hp' hLoad
  records sample level q := if level = old.length then events H.coupling stage sample.val q.1 q.2
    else H.records (BypassJointStationaryNetwork.projection hr hp hp' hLoad old.base stage sample) level q
  measurable_records level q := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact (measurable_events H.coupling stage q.1 q.2).comp measurable_subtypeVal
    · simp only [ite_eq_right he]
      exact (H.measurable_records level q).comp
        (BypassJointStationaryNetwork.projection_preserving hr hp hp' hLoad old.base stage).measurable
  covariance k sample level q := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact events_covariance H.coupling stage q.2 k sample.val q.1
    · simp only [ite_eq_right he]
      exact H.covariance k _ level q
  realized sample level hLevel v := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact ⟨localRealization H.coupling stage sample v⟩
    · simp only [ite_eq_right he]
      exact H.realized _ level (by change level < old.length + 1 at hLevel; omega) v
  envelope hp hp' sample level hLevel v := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      change population _ _ ≤ ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet
        ∂(if level = old.length then BypassPacketHistory.localEvents old.base.input stage sample.val v true else _)
      rw [ite_eq_left he]
      exact local_envelope H.coupling stage sample.val v hp hp'
    · simp only [ite_eq_right he]
      change population _ _ ≤ ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet
        ∂(if level = old.length then _ else original.events _ level (v, true))
      rw [ite_eq_right he]
      exact H.envelope hp hp' _ level (by change level < old.length + 1 at hLevel; omega) v

def native (c : Clock) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    (n : ℕ) → (hn : n < d) →
      History c (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference
        (BypassPacketHistory.native hr hp hp' hLoad n hn)
  | 0, _ => next (source c (BypassPoissonBoundary.layer d hr hp hp'))
      (BypassPoissonBoundary.incomingStage ⟨0, by omega⟩) hr hp hp' hLoad
  | n + 1, hn => next (native c hr hp hp' hLoad n (by omega)) ⟨n, by omega⟩ hr hp hp' hLoad

theorem routing_partition {c : Clock} {old : StationaryLayerClosure.Layer d rate p}
    (C : Coupling c old) (stage : Fin d) (sample : StationaryButterflyStep.Sample d old.Sample) (v : Address d) :
    (events C stage sample v false).map Prod.fst + (events C stage sample v true).map Prod.fst =
      TwoSidedMerge.countingMeasure (arrivals C stage sample.1 v) := by
  unfold events MarkedCampbell.countingMeasure
  rw [Measure.map_sum measurable_fst.aemeasurable, Measure.map_sum measurable_fst.aemeasurable,
    Measure.sum_add_sum]
  congr 1
  funext i
  cases hi : sample.2 v i <;>
    simp [packets, hi, MarkedCampbell.eventMeasure, Measure.map_dirac' measurable_fst, lifetime]

end ButterflyQueues.SlottedBypassPacketHistory
