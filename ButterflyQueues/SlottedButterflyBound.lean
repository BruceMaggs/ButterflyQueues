module
public import ButterflyQueues.SlottedStationarity
public import ButterflyQueues.FifoButterflyRealBound
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedButterflyBound
open Butterfly SlottedTime SlottedStationaryRecords
variable {rate : NNReal} {p : unitInterval}
variable (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

/-- Uniform phasewise bound for the concrete rounded stationary records.
The initial synchronization buffer is included in the input population. -/
theorem phase_bound (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected k hr hp hp' hLoad c phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p) +
        (rate : ENNReal) * ENNReal.ofReal c.width := by
  rw [expected_eq k hr hp hp' hLoad c hPhase hPhase']
  have hOld := StationarySwitchMeans.queue_size_bound_interior k hr hp hp' hLoad j v
  apply add_le_add hOld
  split_ifs
  · exact mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hPhase'.le) (by exact zero_le) (by exact zero_le)
  · exact zero_le

/-- The paper's uniform slotted-time queue-size bound, with no assumed
prefix comparison, Little identity, or input/routing-law premise. The
construction is `SlottedStationaryRecords.records`; its source and routing
law is `SlottedRoutingLaw.native_joint_law`. -/
theorem queue_size_bound (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected k hr hp hp' hLoad c phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2) := by
  have hb := CanonicalFifoButterfly.bound_nonneg rate p hLoad
  have he : 0 ≤ (rate : ℝ) * c.width := mul_nonneg rate.property c.width_pos.le
  calc
    _ ≤ ENNReal.ofReal (CanonicalFifoButterfly.bound rate p) +
        (rate : ENNReal) * ENNReal.ofReal c.width := phase_bound k hr hp hp' hLoad c hPhase hPhase' j v
    _ = ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + (rate : ℝ) * c.width) := by
      have hm : ENNReal.ofReal ((rate : ℝ) * c.width) =
          (rate : ENNReal) * ENNReal.ofReal c.width :=
        (ENNReal.ofReal_mul rate.property).trans
          (congrArg (fun x : ENNReal => x * ENNReal.ofReal c.width) ENNReal.ofReal_coe_nnreal)
      exact (congrArg (fun x : ENNReal => ENNReal.ofReal (CanonicalFifoButterfly.bound rate p) + x) hm.symm).trans
        (ENNReal.ofReal_add hb he).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- Downstream queues also satisfy the paper's sharper correction. The
rounded-record calculation actually preserves their stationary mean. -/
theorem downstream_queue_size_bound (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (hj : j.val ≠ 0) (v : Address (k + 1)) :
    expected k hr hp hp' hLoad c phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + (rate : ℝ) * c.width) := by
  rw [expected_eq k hr hp hp' hLoad c hPhase hPhase', ite_eq_right hj, add_zero]
  exact (StationarySwitchMeans.queue_size_bound_interior k hr hp hp' hLoad j v).trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg rate.property c.width_pos.le)))

 theorem measurable_population (c : Clock) (phase : ℝ) (j : Fin (k + 1)) (v : Address (k + 1)) :
    Measurable (population k hr hp hp' hLoad c phase j v) :=
  ((StationaryPacketHistory.measurable_population phase).comp (measurable_records k hr hp hp' hLoad c j v false)).add
    ((StationaryPacketHistory.measurable_population phase).comp (measurable_records k hr hp hp' hLoad c j v true))

 theorem integrable_population (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    Integrable (fun sample => (population k hr hp hp' hLoad c phase j v sample).toReal)
      (Model k hr hp hp' hLoad).measure :=
  integrable_toReal_of_lintegral_ne_top (measurable_population k hr hp hp' hLoad c phase j v).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (queue_size_bound k hr hp hp' hLoad c hPhase hPhase' j v))

 theorem real_queue_size_bound (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    (∫ sample, (population k hr hp hp' hLoad c phase j v sample).toReal
      ∂(Model k hr hp hp' hLoad).measure) ≤
      CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2 := by
  have hBound := queue_size_bound k hr hp hp' hLoad c hPhase hPhase' j v
  have hFinite : ∀ᵐ sample ∂(Model k hr hp hp' hLoad).measure,
      population k hr hp hp' hLoad c phase j v sample < ⊤ :=
    ae_lt_top (measurable_population k hr hp hp' hLoad c phase j v)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  rw [integral_toReal (measurable_population k hr hp hp' hLoad c phase j v).aemeasurable hFinite]
  apply ENNReal.toReal_le_of_le_ofReal _ hBound
  exact add_nonneg (CanonicalFifoButterfly.bound_nonneg rate p hLoad)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) rate.property) c.width_pos.le) (by norm_num))

end ButterflyQueues.SlottedButterflyBound


