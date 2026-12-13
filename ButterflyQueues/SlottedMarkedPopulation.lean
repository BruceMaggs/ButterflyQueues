module
public import ButterflyQueues.SlottedTime
public import ButterflyQueues.MeasureCampbell
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedMarkedPopulation
open SlottedTime

/-- At a downstream queue both endpoints of each actual lifetime are
rounded forward. This observable describes any phase within slot zero. -/
def batchPresence (packet : LittleLaw.PacketMark) : ENNReal :=
  {p : LittleLaw.PacketMark | -(p.2 : ℝ) ≤ p.1 ∧ p.1 < 0}.indicator (fun _ => 1) packet

/-- At an input queue the arrival remains asynchronous: packets waiting
for synchronization count towards its physical population. -/
def inputPresence (phase : ℝ) (packet : LittleLaw.PacketMark) : ENNReal :=
  {p : LittleLaw.PacketMark | -(p.2 : ℝ) ≤ p.1 ∧ p.1 ≤ phase}.indicator (fun _ => 1) packet

 theorem measurable_batchPresence : Measurable batchPresence := by
  apply measurable_const.indicator
  exact (measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd).neg
    measurable_fst).inter (measurableSet_lt measurable_fst measurable_const)
 theorem measurable_inputPresence (phase : ℝ) : Measurable (inputPresence phase) := by
  apply measurable_const.indicator
  exact (measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd).neg
    measurable_fst).inter (measurableSet_le measurable_fst measurable_const)

/-- Exact physical interpretation of the downstream indicator. -/
theorem batchPresence_eq_rounded (c : Clock) {phase : ℝ} (hp : 0 ≤ phase)
    (hp' : phase < c.width) (packet : LittleLaw.PacketMark) :
    batchPresence packet = if c.next packet.1 ≤ phase ∧
      phase < c.next (packet.1 + (packet.2 : ℝ)) then 1 else 0 := by
  classical
  have hd : phase < c.next (packet.1 + (packet.2 : ℝ)) ↔ -(packet.2 : ℝ) ≤ packet.1 := by
    rw [← not_le, c.next_le_phase_iff hp hp']
    constructor <;> intro h <;> linarith
  simp only [batchPresence, Set.indicator_apply, Set.mem_ofPred_eq,
    c.next_le_phase_iff hp hp', hd, and_comm]

 theorem inputPresence_eq_rounded (c : Clock) {phase : ℝ} (hp : 0 ≤ phase)
    (hp' : phase < c.width) (packet : LittleLaw.PacketMark) :
    inputPresence phase packet = if packet.1 ≤ phase ∧
      phase < c.next (packet.1 + (packet.2 : ℝ)) then 1 else 0 := by
  classical
  have hd : phase < c.next (packet.1 + (packet.2 : ℝ)) ↔ -(packet.2 : ℝ) ≤ packet.1 := by
    rw [← not_le, c.next_le_phase_iff hp hp']
    constructor <;> intro h <;> linarith
  simp only [inputPresence, Set.indicator_apply, Set.mem_ofPred_eq, hd, and_comm]

 theorem batch_single_integral (duration : NNReal) :
    (∫⁻ arrival : ℝ, batchPresence (arrival, duration)) = (duration : ENNReal) := by
  change (∫⁻ arrival : ℝ, (Set.Ico (-(duration : ℝ)) 0).indicator (fun _ => (1 : ENNReal)) arrival) = _
  rw [lintegral_indicator measurableSet_Ico]
  simp only [setLIntegral_const, one_mul, Real.volume_Ico, sub_neg_eq_add, zero_add,
    ENNReal.ofReal_coe_nnreal]

 theorem input_single_integral (phase : ℝ) (hp : 0 ≤ phase) (duration : NNReal) :
    (∫⁻ arrival : ℝ, inputPresence phase (arrival, duration)) =
      (duration : ENNReal) + ENNReal.ofReal phase := by
  change (∫⁻ arrival : ℝ, (Set.Icc (-(duration : ℝ)) phase).indicator (fun _ => (1 : ENNReal)) arrival) = _
  rw [lintegral_indicator measurableSet_Icc]
  simp only [setLIntegral_const, one_mul, Real.volume_Icc, sub_neg_eq_add]
  change ENNReal.ofReal (phase + (duration : ℝ)) = (duration : ENNReal) + ENNReal.ofReal phase
  exact (ENNReal.ofReal_add hp duration.property).trans
    ((congrArg (fun x : ENNReal => ENNReal.ofReal phase + x)
      (ENNReal.ofReal_coe_nnreal (p := duration))).trans (add_comm _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Stationary mean population after rounding both lifetime endpoints.
This uses the proved Campbell formula; no independence of delays is assumed. -/
theorem batch_mean (process : MeasureCampbell.Process Ω P) :
    (∫⁻ sample, ∫⁻ packet, batchPresence packet ∂process.events sample ∂P) =
      process.rate * process.meanDelay := by
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [process.campbell batchPresence measurable_batchPresence]
  congr 1
  have hs : (∫⁻ a : ℝ, ∫⁻ d : NNReal, batchPresence (a, d) ∂process.palmDuration) =
      ∫⁻ d : NNReal, (∫⁻ a : ℝ, batchPresence (a, d)) ∂process.palmDuration :=
    lintegral_lintegral_swap measurable_batchPresence.aemeasurable
  rw [hs]
  simp only [batch_single_integral, MeasureCampbell.Process.meanDelay]

/-- The asynchronous input buffer contributes arrival-rate times phase
in addition to the original stationary population. -/
theorem input_mean (process : MeasureCampbell.Process Ω P) (phase : ℝ) (hp : 0 ≤ phase) :
    (∫⁻ sample, ∫⁻ packet, inputPresence phase packet ∂process.events sample ∂P) =
      process.rate * process.meanDelay + process.rate * ENNReal.ofReal phase := by
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [process.campbell _ (measurable_inputPresence phase)]
  have hs : (∫⁻ a : ℝ, ∫⁻ d : NNReal, inputPresence phase (a, d) ∂process.palmDuration) =
      ∫⁻ d : NNReal, (∫⁻ a : ℝ, inputPresence phase (a, d)) ∂process.palmDuration :=
    lintegral_lintegral_swap (measurable_inputPresence phase).aemeasurable
  rw [hs]
  simp_rw [input_single_integral phase hp]
  rw [lintegral_add_right _ measurable_const]
  simp only [lintegral_const, measure_univ, mul_one, MeasureCampbell.Process.meanDelay, mul_add]

end ButterflyQueues.SlottedMarkedPopulation



