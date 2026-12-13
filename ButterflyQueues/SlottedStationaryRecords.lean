module
public import ButterflyQueues.SlottedRoutingLaw
public import ButterflyQueues.SlottedMarkedPopulation
public import ButterflyQueues.NativeRateCalibration
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedStationaryRecords
open Butterfly SlottedTime SlottedMarkedPopulation

/-- Input-buffer arrival is the actual external epoch; downstream arrival
is a grid epoch. In both cases service completes at the rounded departure. -/
def birth (c : Clock) (input : Bool) (packet : LittleLaw.PacketMark) : ℝ :=
  if input then packet.1 else c.next packet.1

def endpoint (c : Clock) (packet : LittleLaw.PacketMark) : ℝ :=
  c.next (packet.1 + (packet.2 : ℝ))

def roundPacket (c : Clock) (input : Bool) (packet : LittleLaw.PacketMark) : LittleLaw.PacketMark :=
  (birth c input packet, (endpoint c packet - birth c input packet).toNNReal)

 theorem birth_le_endpoint (c : Clock) (input : Bool) (packet : LittleLaw.PacketMark) :
    birth c input packet ≤ endpoint c packet := by
  have h : packet.1 ≤ packet.1 + (packet.2 : ℝ) := le_add_of_nonneg_right packet.2.property
  cases input
  · exact c.next_mono h
  · exact h.trans (c.lt_next _).le

 theorem measurable_roundPacket (c : Clock) (input : Bool) : Measurable (roundPacket c input) := by
  have hb : Measurable (birth c input) := by
    cases input
    · exact (SlottedRoutingLaw.measurable_next c).comp measurable_fst
    · exact measurable_fst
  have hd : Measurable (endpoint c) := (SlottedRoutingLaw.measurable_next c).comp
    (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))
  exact hb.prodMk ((hd.sub hb).real_toNNReal)

 theorem departure_roundPacket (c : Clock) (input : Bool) (packet : LittleLaw.PacketMark) :
    (roundPacket c input packet).1 + ((roundPacket c input packet).2 : ℝ) = endpoint c packet := by
  change birth c input packet + ((endpoint c packet - birth c input packet).toNNReal : ℝ) = _
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (birth_le_endpoint c input packet))]
  ring

 theorem presence_roundPacket (c : Clock) (input : Bool) {phase : ℝ}
    (hp : 0 ≤ phase) (hp' : phase < c.width) (packet : LittleLaw.PacketMark) :
    LittleLaw.presentAt phase (roundPacket c input packet) =
      if input then inputPresence phase packet else batchPresence packet := by
  classical
  rw [LittleLaw.presentAt, departure_roundPacket]
  cases input
  · simpa only [Bool.false_eq_true, ite_false, roundPacket, birth,
      Set.indicator_apply, Set.mem_Ico, endpoint] using
      (batchPresence_eq_rounded c hp hp' packet).symm
  · simpa only [ite_true, roundPacket, birth, Set.indicator_apply, Set.mem_Ico, endpoint] using
      (inputPresence_eq_rounded c hp hp' packet).symm

/-- The actual transformed point measure, including packet multiplicities. -/
def rounded (c : Clock) (input : Bool) (events : Measure LittleLaw.PacketMark) : Measure LittleLaw.PacketMark :=
  events.map (roundPacket c input)

 theorem measurable_rounded (c : Clock) (input : Bool) : Measurable (rounded c input) :=
  Measure.measurable_map _ (measurable_roundPacket c input)

 theorem population_rounded (c : Clock) (input : Bool) (events : Measure LittleLaw.PacketMark)
    {phase : ℝ} (hp : 0 ≤ phase) (hp' : phase < c.width) :
    StationaryPacketHistory.population (rounded c input events) phase =
      ∫⁻ packet, (if input then inputPresence phase packet else batchPresence packet) ∂events := by
  rw [StationaryPacketHistory.population, rounded,
    lintegral_map (StationaryPacketHistory.measurable_presence phase) (measurable_roundPacket c input)]
  exact lintegral_congr (presence_roundPacket c input hp hp')

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

 theorem mean_rounded (c : Clock) (input : Bool) (process : MeasureCampbell.Process Ω P)
    {phase : ℝ} (hp : 0 ≤ phase) (hp' : phase < c.width) :
    (∫⁻ sample, StationaryPacketHistory.population (rounded c input (process.events sample)) phase ∂P) =
      process.rate * process.meanDelay + if input then process.rate * ENNReal.ofReal phase else 0 := by
  simp_rw [population_rounded c input _ hp hp']
  cases input
  · simpa using batch_mean process
  · simpa using input_mean process phase hp

variable {rate : NNReal} {p : unitInterval}
variable (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

abbrev Model := NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)

/-- Stationary records on the very same space carrying the joint rounded
source and independent routing law of `SlottedRoutingLaw.native_joint_law`. -/
def records (c : Clock) (sample : (Model k hr hp hp' hLoad).Sample)
    (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) : Measure LittleLaw.PacketMark :=
  rounded c (decide (j.val = 0)) ((MeasureCampbell.native k hr hp hp' hLoad j v port).events
    ((Model k hr hp hp' hLoad).projection sample))

 theorem measurable_records (c : Clock) (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) :
    Measurable (fun sample => records k hr hp hp' hLoad c sample j v port) :=
  ((measurable_rounded c _).comp (MeasureCampbell.native k hr hp hp' hLoad j v port).measurable_events).comp
    (Model k hr hp hp' hLoad).projection_preserving.measurable

def population (c : Clock) (phase : ℝ) (j : Fin (k + 1)) (v : Address (k + 1))
    (sample : (Model k hr hp hp' hLoad).Sample) : ENNReal :=
  StationaryPacketHistory.population (records k hr hp hp' hLoad c sample j v false) phase +
  StationaryPacketHistory.population (records k hr hp hp' hLoad c sample j v true) phase

def expected (c : Clock) (phase : ℝ) (j : Fin (k + 1)) (v : Address (k + 1)) : ENNReal :=
  ∫⁻ sample, population k hr hp hp' hLoad c phase j v sample ∂(Model k hr hp hp' hLoad).measure

 theorem expected_eq (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected k hr hp hp' hLoad c phase j v =
      StationarySwitchMeans.nodeMean k hr hp hp' hLoad j v +
        if j.val = 0 then (rate : ENNReal) * ENNReal.ofReal phase else 0 := by
  let M := Model k hr hp hp' hLoad
  let proc := MeasureCampbell.native k hr hp hp' hLoad j v
  have hMeas (port : Bool) : Measurable (fun sample : M.reference.base.Sample =>
      StationaryPacketHistory.population (rounded c (decide (j.val = 0)) ((proc port).events sample)) phase) :=
    (StationaryPacketHistory.measurable_population phase).comp ((measurable_rounded c _).comp (proc port).measurable_events)
  have hPort (port : Bool) := mean_rounded c (decide (j.val = 0)) (proc port) hPhase hPhase'
  have hOrig : (proc false).rate * (proc false).meanDelay + (proc true).rate * (proc true).meanDelay =
      StationarySwitchMeans.nodeMean k hr hp hp' hLoad j v := by
    rw [← MeasureCampbell.native_little_law, ← MeasureCampbell.native_little_law]
    rw [← lintegral_add_left]
    · rfl
    · exact FifoPopulationAccounting.measurable_countOfWork.comp
        ((M.reference.measurable_state 0 j.val (v, false)))
  unfold expected population records
  change (∫⁻ sample, (fun s : M.reference.base.Sample =>
    StationaryPacketHistory.population (rounded c (decide (j.val = 0)) ((proc false).events s)) phase +
    StationaryPacketHistory.population (rounded c (decide (j.val = 0)) ((proc true).events s)) phase)
      (M.projection sample) ∂M.measure) = _
  have hComp := M.projection_preserving.lintegral_comp
    (show Measurable (fun s : M.reference.base.Sample =>
      StationaryPacketHistory.population (rounded c (decide (j.val = 0)) ((proc false).events s)) phase +
      StationaryPacketHistory.population (rounded c (decide (j.val = 0)) ((proc true).events s)) phase)
      from (hMeas false).add (hMeas true))
  rw [hComp, lintegral_add_left (hMeas false), hPort false, hPort true]
  have hRate : (proc false).rate + (proc true).rate = (rate : ENNReal) := by
    rw [NativeRateCalibration.native_rate, NativeRateCalibration.native_rate]
    exact NativeRateCalibration.port_rates_sum rate p
  by_cases hj : j.val = 0
  · simp only [hj, decide_true, Bool.true_eq, ite_true]
    calc
      _ = ((proc false).rate * (proc false).meanDelay + (proc true).rate * (proc true).meanDelay) +
          ((proc false).rate + (proc true).rate) * ENNReal.ofReal phase := by
        rw [add_mul]
        ac_rfl
      _ = _ := by rw [hOrig, hRate]
  · simp only [hj, decide_false, Bool.false_eq_true, ite_false, add_zero]
    exact hOrig

end ButterflyQueues.SlottedStationaryRecords


