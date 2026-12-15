module
public import ButterflyQueues.SlottedBypassRounding
public import ButterflyQueues.SlottedMarkedPopulation
set_option linter.style.header false
@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedBypassPopulation
open SlottedTime SlottedBypassRounding

theorem upper_width (c : Clock) : upper c c.width = c.width := by
  apply upper_of_aligned
  exact ⟨1, by simp [Clock.width]⟩

/-- An asynchronous arrival whose ceiling agrees with the continuous
arrival can only contribute an old packet or a packet from the next slot's
arrival window. No packet-identity agreement between disciplines is used. -/
theorem presence_envelope (c : Clock) {phase : ℝ} (hp : 0 ≤ phase)
    (hp' : phase < c.width) (packet : LittleLaw.PacketMark) (birth : ℝ)
    (hBirth : upper c birth = upper c packet.1) :
    (if birth ≤ phase ∧ phase < upper c (packet.1 + (packet.2 : ℝ)) then (1 : ENNReal) else 0) ≤
      SlottedMarkedPopulation.inputPresence c.width packet := by
  classical
  by_cases h : birth ≤ phase ∧ phase < upper c (packet.1 + (packet.2 : ℝ))
  · have hEnd : 0 < packet.1 + (packet.2 : ℝ) := by
      have hn : ¬ upper c (packet.1 + (packet.2 : ℝ)) ≤ phase := not_le.mpr h.2
      rw [upper_le_phase_iff c hp hp'] at hn
      exact lt_of_not_ge hn
    have hArr : packet.1 ≤ c.width := by
      apply (le_upper c packet.1).trans
      rw [← hBirth]
      exact (upper_mono c (h.1.trans hp'.le)).trans_eq (upper_width c)
    have he : -(packet.2 : ℝ) ≤ packet.1 := by linarith
    simp [h, SlottedMarkedPopulation.inputPresence, he, hArr]
  · simp only [h, ite_false]
    exact zero_le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A coupled physical population, indexed by the original stationary
records. Instantiating this with a network requires proving `hBirth` below;
the theorem does not manufacture that stationary network coupling. -/
def population (c : Clock) (birth : Ω → LittleLaw.PacketMark → ℝ)
    (events : Ω → Measure LittleLaw.PacketMark) (phase : ℝ) (sample : Ω) : ENNReal :=
  ∫⁻ packet, if birth sample packet ≤ phase ∧
    phase < upper c (packet.1 + (packet.2 : ℝ)) then 1 else 0 ∂events sample

/-- Campbell's formula bounds the whole extra slot window, avoiding any
assumption that the downstream arrival process is Poisson. -/
theorem mean_population_le (process : MeasureCampbell.Process Ω μ)
    (c : Clock) (birth : Ω → LittleLaw.PacketMark → ℝ)
    {phase : ℝ} (hp : 0 ≤ phase) (hp' : phase < c.width)
    (hBirth : ∀ᵐ sample ∂μ, ∀ᵐ packet ∂process.events sample,
      upper c (birth sample packet) = upper c packet.1) :
    (∫⁻ sample, population c birth process.events phase sample ∂μ) ≤
      process.rate * process.meanDelay + process.rate * ENNReal.ofReal c.width := by
  calc
    _ ≤ ∫⁻ sample, ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet
        ∂process.events sample ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hBirth] with sample hs
      apply lintegral_mono_ae
      filter_upwards [hs] with packet h
      exact presence_envelope c hp hp' packet (birth sample packet) h
    _ = _ := SlottedMarkedPopulation.input_mean process c.width c.width_pos.le

end ButterflyQueues.SlottedBypassPopulation
