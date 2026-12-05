module
public import ButterflyQueues.MeasureCampbell
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativePacketMarginals
open Butterfly StationaryPacketHistory
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem next_old_intensity (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : JointStationaryNetwork.StatefulLayer d rate p) (records : Marking old)
    (stage : Fin d) (level : ℕ) (hLevel : level ≠ old.length) (q : Address d × Bool) :
    (StationaryPacketHistory.next hr hp hp' hLoad old records stage).intensity
      (JointStationaryNetwork.next hr hp hp' hLoad old stage) level q = records.intensity old level q := by
  ext s hs
  rw [Marking.intensity, Marking.intensity, Measure.bind_apply hs
    ((StationaryPacketHistory.next hr hp hp' hLoad old records stage).measurable_events level q).aemeasurable,
    Measure.bind_apply hs (records.measurable_events level q).aemeasurable]
  calc
    _ = ∫⁻ sample, records.events (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) level q s
        ∂(JointStationaryNetwork.next hr hp hp' hLoad old stage).base.measure := by
      apply lintegral_congr
      intro sample
      change (if level = old.length then StationaryButterflyStep.snapshot old.base.input stage sample.val q.1 q.2
        else records.events (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) level q) s = _
      rw [ite_eq_right hLevel]
    _ = _ := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).lintegral_comp
      ((Measure.measurable_coe hs).comp (records.measurable_events level q))

/-- Adding later physical FIFO levels does not alter the law of retained
earlier packet measures, including their entire marked first moments. -/
theorem prefix_intensity (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (n m : ℕ) (hn : n < d) (hm : m < d) (hNM : n ≤ m)
    (level : ℕ) (hLevel : level < n + 1) (q : Address d × Bool) :
    (native hr hp hp' hLoad m hm).intensity (NativeFifoHistory.model hr hp hp' hLoad m hm).reference level q =
      (native hr hp hp' hLoad n hn).intensity (NativeFifoHistory.model hr hp hp' hLoad n hn).reference level q := by
  induction m with
  | zero =>
      have hN : n = 0 := by omega
      subst n
      rfl
  | succ m ih =>
      by_cases h : n = m + 1
      · subst n; rfl
      · have hNM' : n ≤ m := by omega
        calc
          _ = (native hr hp hp' hLoad m (by omega)).intensity
              (NativeFifoHistory.model hr hp hp' hLoad m (by omega)).reference level q :=
            next_old_intensity hr hp hp' hLoad _ _ ⟨m, by omega⟩ level
              (by rw [NativeFifoHistory.reference_length]; omega) q
          _ = _ := ih (by omega) hNM'

/-- A concrete Palm process for every finite prefix of the same network.
Its compact-time finiteness is inherited from the completed network's actual
marked marginal, rather than supplied as a premise. -/
def process (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (n : ℕ) (hn : n < k + 1) (j : Fin (n + 1)) (v : Address (k + 1)) (port : Bool) :
    MeasureCampbell.Process (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.Sample
      (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure where
  events sample := (native hr hp hp' hLoad n hn).events sample j.val (v, port)
  measurable_events := (native hr hp hp' hLoad n hn).measurable_events j.val (v, port)
  stationary h := (native hr hp hp' hLoad n hn).events_stationary _ j.val (v, port) h
  finite_time_intensity := by
    have hEq := prefix_intensity (d := k + 1) hr hp hp' hLoad n k hn (by omega) (by omega) j.val j.isLt (v, port)
    have hFinite := StationaryPacketService.native_finite_time k hr hp hp' hLoad ⟨j.val, by omega⟩ v port
    rw [hEq] at hFinite
    exact hFinite
end ButterflyQueues.NativePacketMarginals