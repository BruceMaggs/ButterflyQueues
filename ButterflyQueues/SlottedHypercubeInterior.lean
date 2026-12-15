module
public import ButterflyQueues.SlottedBypassPacketHistory
public import ButterflyQueues.BypassPacketRates
public import ButterflyQueues.BypassStationaryRecurrence
public import ButterflyQueues.SlottedHypercubeBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedHypercubeInterior
open Butterfly SlottedTime StationaryPacketHistory
variable {rate : NNReal} {p : unitInterval}

abbrev Model (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :=
  (BypassNativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference

def records (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) : (Model k hr hp hp' hLoad).base.Sample → ℕ → (Address (k + 1) × Bool) → Measure LittleLaw.PacketMark :=
  (SlottedBypassPacketHistory.native c hr hp hp' hLoad k (by omega)).records

theorem per_edge_bound (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (edge : Hypercube.Edge (k + 1)) :
    (∫⁻ sample, population (records k hr hp hp' hLoad c sample edge.2.val (edge.1, true)) phase
      ∂(Model k hr hp hp' hLoad).base.measure) ≤
        ENNReal.ofReal (Hypercube.edgeBound rate p + ((rate : ℝ) * p) * c.width) := by
  let original := BypassPacketHistory.native (d := k + 1) hr hp hp' hLoad k (by omega)
  let process := BypassPacketRates.nativeProcess (d := k + 1) hr hp hp' hLoad k (by omega)
    edge.2.val edge.2.isLt edge.1 true
  have hRate : process.rate = ENNReal.ofReal ((rate : ℝ) * p) := by
    rw [BypassPacketRates.nativeProcess_rate, ← ENNReal.ofReal_coe_nnreal,
      RoutedPoissonSourceLaw.portRate, PoissonColourCounts.routing_rate]
    rfl
  have hMean : process.rate * process.meanDelay ≤ ENNReal.ofReal (Hypercube.edgeBound rate p) := by
    rw [← process.little_law]
    have hAccount := original.accounting 0
    have he : (∫⁻ sample, population (process.events sample) 0 ∂(Model k hr hp hp' hLoad).base.measure) =
        ∫⁻ sample, FifoPopulationAccounting.countOfWork ((Model k hr hp hp' hLoad).state 0 sample edge.2.val (edge.1, true))
          ∂(Model k hr hp hp' hLoad).base.measure := by
      apply lintegral_congr_ae
      filter_upwards [hAccount] with sample hs
      exact hs edge.2.val (by rw [BypassNativeFifoHistory.reference_length]; exact edge.2.isLt) (edge.1, true)
    rw [he]
    exact BypassStationaryRecurrence.edge_bound_interior k hr hp hp' hLoad edge
  calc
    _ ≤ ∫⁻ sample, ∫⁻ packet, SlottedMarkedPopulation.inputPresence c.width packet ∂process.events sample
        ∂(Model k hr hp hp' hLoad).base.measure := by
      apply lintegral_mono
      intro sample
      exact (SlottedBypassPacketHistory.native c hr hp hp' hLoad k (by omega)).envelope
        hPhase hPhase' sample edge.2.val
        (by rw [BypassNativeFifoHistory.reference_length]; exact edge.2.isLt) edge.1
    _ = process.rate * process.meanDelay + process.rate * ENNReal.ofReal c.width :=
      SlottedMarkedPopulation.input_mean process c.width c.width_pos.le
    _ ≤ ENNReal.ofReal (Hypercube.edgeBound rate p) +
        ENNReal.ofReal ((rate : ℝ) * p) * ENNReal.ofReal c.width := by
      rw [hRate] at hMean ⊢
      exact add_le_add hMean le_rfl
    _ = _ := by
      have hrho : 0 ≤ (rate : ℝ) * p := mul_nonneg rate.coe_nonneg p.property.1
      rw [← ENNReal.ofReal_mul hrho,
        ENNReal.ofReal_add (Hypercube.edgeBound_nonneg rate p hLoad) (mul_nonneg hrho c.width_pos.le)]

end ButterflyQueues.SlottedHypercubeInterior
