module
public import ButterflyQueues.PacketJourneyCovariance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PacketJourneyTransport
open Butterfly TwoSidedMerge TailCoupling PacketJourneyStep PacketJourneyCovariance
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

theorem packetIndex_time (a : Stream) {t : ℝ} (hEvent : t ∈ Set.range a.time) :
    a.time (packetIndex a t) = t := by
  obtain ⟨i, rfl⟩ := hEvent
  have hCut : i < timeCut a.time (a.time i) := by
    by_contra h
    exact (lt_irrefl (a.time i)) ((timeCut_spec a (a.time i) i).mpr (by omega))
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have hIndex := (timeCut_spec a (a.time i) (packetIndex a (a.time i))).mp h
    unfold packetIndex at hIndex
    omega
  · exact a.ordered (by unfold packetIndex; omega)

theorem countingMeasure_packetIndex_map {E : Type*} [MeasurableSpace E]
    (a : Stream) (hStrict : StrictMono a.time) (f : ℤ → E) :
    (countingMeasure a).map (fun t => f (packetIndex a t)) = Measure.sum (fun i : ℤ => Measure.dirac (f i)) := by
  have hIndex : Measurable (packetIndex a) := measurable_packetIndex (fun _ : ℝ => a)
    (fun _ => measurable_const) id measurable_id
  have hf : Measurable (fun t => f (packetIndex a t)) := (measurable_of_countable f).comp hIndex
  rw [countingMeasure, Measure.map_sum hf.aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_dirac' hf, packetIndex_at_event a hStrict i]

theorem physical_packets_index_map {E : Type*} [MeasurableSpace E]
    (events : Measure LittleLaw.PacketMark) (a : Stream) (hStrict : StrictMono a.time)
    (hOutput : events.map MarkedCampbell.departureEpoch = countingMeasure a) (f : ℤ → E) :
    events.map (fun packet => f (packetIndex a (MarkedCampbell.departureEpoch packet))) =
      Measure.sum (fun i : ℤ => Measure.dirac (f i)) := by
  have hIndex : Measurable (packetIndex a) := measurable_packetIndex (fun _ : ℝ => a)
    (fun _ => measurable_const) id measurable_id
  have hf : Measurable (fun t => f (packetIndex a t)) := (measurable_of_countable f).comp hIndex
  rw [← countingMeasure_packetIndex_map a hStrict f, ← hOutput,
    Measure.map_map hf MarkedCampbell.measurable_departureEpoch]
  rfl

/-- One hop retains the actual local arrival and departure epochs. -/
abbrev Hop (d : ℕ) := (Address d × Bool) × (ℝ × ℝ)

def hop (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (t : ℝ) : Hop d :=
  let i := packetIndex (input.output pair.val.1 v port) t
  ((destination stage v port, outgoingPort input stage pair v port i),
    (t, nextDeparture input stage pair v port i))

theorem hop_release (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (t : ℝ)
    (hEvent : t ∈ Set.range (input.output pair.val.1 v port).time) :
    t + 1 ≤ (hop input stage pair v port t).2.2 := by
  have h := nextDeparture_release input stage pair v port (packetIndex (input.output pair.val.1 v port) t)
  rw [packetIndex_time _ hEvent] at h
  exact h

theorem measurable_hop (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (v : Address d) (port : Bool) :
    Measurable (fun data : StationaryButterflyStep.GoodSample input stage × ℝ =>
      hop input stage data.1 v port data.2) := by
  let a : (StationaryButterflyStep.GoodSample input stage × ℝ) → Stream :=
    fun data => input.output data.1.val.1 v port
  have hIndex : Measurable (fun data : StationaryButterflyStep.GoodSample input stage × ℝ => packetIndex (a data) data.2) :=
    measurable_packetIndex a (fun i => (input.measurable_time v port i).comp
      (measurable_fst.comp (measurable_subtypeVal.comp measurable_fst))) _ measurable_snd
  have hPort : Measurable (fun data : StationaryButterflyStep.GoodSample input stage × ℝ =>
      outgoingPort input stage data.1 v port (packetIndex (a data) data.2)) :=
    BilateralSelection.measurable_integer_eval _
      (fun i => (measurable_outgoingPort input stage v port i).comp measurable_fst) _ hIndex
  have hDeparture : Measurable (fun data : StationaryButterflyStep.GoodSample input stage × ℝ =>
      nextDeparture input stage data.1 v port (packetIndex (a data) data.2)) :=
    BilateralSelection.measurable_integer_eval _
      (fun i => (measurable_nextDeparture input stage v port i).comp measurable_fst) _ hIndex
  exact (measurable_const.prodMk hPort).prodMk (measurable_snd.prodMk hDeparture)

def translateHop (h : ℝ) (trip : Hop d) : Hop d :=
  (trip.1, (trip.2.1 + h, trip.2.2 + h))

theorem hop_covariance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (h : ℝ) (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (t : ℝ) :
    hop input stage (StationaryButterflyStep.goodTimeShift input stage h pair) v port (t + h) =
      translateHop h (hop input stage pair v port t) := by
  have hIndex := packetIndex_covariance (input.output pair.val.1 v port)
    (input.output (input.timeShift h pair.val.1) v port) h (input.offset h pair.val.1 v port)
    (input.covariance h pair.val.1 v port) t
  let i := packetIndex (input.output (input.timeShift h pair.val.1) v port) (t + h)
  have hPort := outgoingPort_covariance input stage h pair v port i
  have hDeparture := nextDeparture_covariance input stage h pair v port i
  rw [hIndex] at hPort hDeparture
  exact Prod.ext (Prod.ext rfl hPort) (Prod.ext rfl hDeparture)
/-- A packet's current output port and actual departure epoch. -/
abbrev Position (d : ℕ) := (Address d × Bool) × ℝ

def advance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (packet : Position d) : Position d :=
  let next := hop input stage pair packet.1.1 packet.1.2 packet.2
  (next.1, next.2.2)

theorem measurable_variable_hop (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d) :
    Measurable (fun data : StationaryButterflyStep.GoodSample input stage × Position d =>
      hop input stage data.1 data.2.1.1 data.2.1.2 data.2.2) := by
  have hEval : Measurable (fun data : (Address d × Bool) × (StationaryButterflyStep.GoodSample input stage × ℝ) =>
      hop input stage data.2.1 data.1.1 data.1.2 data.2.2) :=
    measurable_from_prod_countable_right (fun q => measurable_hop input stage q.1 q.2)
  have hPack : Measurable (fun data : StationaryButterflyStep.GoodSample input stage × Position d =>
      (data.2.1, (data.1, data.2.2))) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hResult := hEval.comp hPack
  simp only [Function.comp_def] at hResult
  with_reducible exact hResult

theorem measurable_advance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d) :
    Measurable (fun data : StationaryButterflyStep.GoodSample input stage × Position d =>
      advance input stage data.1 data.2) := by
  have hm := measurable_variable_hop input stage
  exact (measurable_fst.comp hm).prodMk (measurable_snd.comp (measurable_snd.comp hm))

def translatePosition (h : ℝ) (packet : Position d) : Position d := (packet.1, packet.2 + h)

theorem advance_covariance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (h : ℝ) (pair : StationaryButterflyStep.GoodSample input stage) (packet : Position d) :
    advance input stage (StationaryButterflyStep.goodTimeShift input stage h pair) (translatePosition h packet) =
      translatePosition h (advance input stage pair packet) := by
  have hHop := hop_covariance input stage h pair packet.1.1 packet.1.2 packet.2
  apply Prod.ext
  · change (hop input stage (StationaryButterflyStep.goodTimeShift input stage h pair)
        packet.1.1 packet.1.2 (packet.2 + h)).1 = (hop input stage pair packet.1.1 packet.1.2 packet.2).1
    have hQ := congrArg (fun trip : Hop d => trip.1) hHop
    simpa only [translateHop] using hQ
  · change (hop input stage (StationaryButterflyStep.goodTimeShift input stage h pair)
        packet.1.1 packet.1.2 (packet.2 + h)).2.2 = (hop input stage pair packet.1.1 packet.1.2 packet.2).2.2 + h
    have hD := congrArg (fun trip : Hop d => trip.2.2) hHop
    simpa only [translateHop] using hD

theorem advance_output_event (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (packet : Position d) :
    (advance input stage pair packet).2 ∈ Set.range
      (StationaryButterflyStep.regularOutput input stage pair
        (advance input stage pair packet).1.1 (advance input stage pair packet).1.2).time := by
  let i := packetIndex (input.output pair.val.1 packet.1.1 packet.1.2) packet.2
  exact ⟨BilateralSelection.selectedRank (pair.val.2 (destination stage packet.1.1 packet.1.2))
    (outgoingPort input stage pair packet.1.1 packet.1.2 i) (arrivalRank input stage pair.val.1 packet.1.1 packet.1.2 i),
    (nextDeparture_eq_output input stage pair packet.1.1 packet.1.2 i).symm⟩

theorem advance_release (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (packet : Position d)
    (hEvent : packet.2 ∈ Set.range (input.output pair.val.1 packet.1.1 packet.1.2).time) :
    packet.2 + 1 ≤ (advance input stage pair packet).2 :=
  hop_release input stage pair packet.1.1 packet.1.2 packet.2 hEvent
end ButterflyQueues.PacketJourneyTransport