module
public import ButterflyQueues.BoundaryQueueCoupling
public import ButterflyQueues.BoundaryInputs
public import ButterflyQueues.MarkedWorkload

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace ButterflyQueues.BoundarySnapshot
open Butterfly MarkedCampbell

def upstream {d : ℕ} (active : Bool) (stage : ℕ) (v : Address d) : Address d :=
  if h : stage < d then nextAddress ⟨stage, h⟩ v active else v

def origin {d : ℕ} (active : Bool) : ℕ → Address d → Address d
  | 0, v => v
  | n + 1, v => origin active n (upstream active n v)

def cascade (offset : ℝ) (event : Mark) : Mark := (departureEpoch event + offset, 1)

theorem measurable_cascade (offset : ℝ) : Measurable (cascade offset) :=
  (measurable_departureEpoch.add_const offset).prodMk measurable_const

theorem cascade_translate (offset h : ℝ) (event : Mark) :
    cascade offset (translate h event) = translate h (cascade offset event) := by
  ext <;> simp only [cascade, translate, departureEpoch]; ring

noncomputable def events {d : ℕ} (active : Bool) (cfg : StationaryFirstMerge.Configuration d)
    (level : ℕ) (v : Address d) (port : Bool) : Measure Mark :=
  if port = active then if level = 0 then cfg v active else
    (cfg (origin active level v) active).map (cascade ((level : ℝ) - 1)) else 0

noncomputable def snapshot {d : ℕ} (active : Bool) (t : ℝ)
    (cfg : StationaryFirstMerge.Configuration d) : Arc d → ℝ :=
  fun arc => (MarkedWorkload.workload (events active cfg arc.1 arc.2.1 arc.2.2) t).toReal

theorem measurable_events {d : ℕ} (active : Bool) (level : ℕ) (v : Address d) (port : Bool) :
    Measurable (fun cfg : StationaryFirstMerge.Configuration d => events active cfg level v port) := by
  unfold events
  split_ifs
  · exact (measurable_pi_apply active).comp (measurable_pi_apply v)
  · exact (Measure.measurable_map _ (measurable_cascade _)).comp
      ((measurable_pi_apply active).comp (measurable_pi_apply _))
  · exact measurable_const

theorem measurable_snapshot {d : ℕ} (active : Bool) (t : ℝ) :
    Measurable (@snapshot d active t) :=
  measurable_pi_iff.mpr (fun arc =>
    ((MarkedWorkload.measurable_workload t).comp
      (measurable_events active arc.1 arc.2.1 arc.2.2)).ennreal_toReal)

theorem events_translate {d : ℕ} (active : Bool) (cfg : StationaryFirstMerge.Configuration d)
    (level : ℕ) (v : Address d) (port : Bool) (h : ℝ) :
    events active (StationaryFirstMerge.moveOrigin (-h) cfg) level v port =
      (events active cfg level v port).map (translate h) := by
  simp only [events]
  split_ifs
  · change (cfg v active).map (translate (- -h)) = _
    rw [neg_neg]
  · change ((cfg (origin active level v) active).map (translate (- -h))).map _ = _
    rw [neg_neg, Measure.map_map (measurable_cascade _) (measurable_translate h),
      Measure.map_map (measurable_translate h) (measurable_cascade _)]
    congr 1
    funext event
    exact cascade_translate _ _ _
  · simp

theorem snapshot_translate {d : ℕ} (active : Bool) (t h : ℝ)
    (cfg : StationaryFirstMerge.Configuration d) :
    snapshot active (t + h) (StationaryFirstMerge.moveOrigin (-h) cfg) = snapshot active t cfg := by
  funext arc
  unfold snapshot
  rw [events_translate, MarkedWorkload.workload_translate]

theorem snapshot_identDistrib {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate) (active : Bool) (t : ℝ) :
    IdentDistrib (snapshot (d := d) active t) (snapshot active 0)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active))
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
  have hp := StationaryFirstMerge.moveOrigin_preserving d hr (BoundaryInputs.routingParameter active) (-t)
  refine ⟨(measurable_snapshot active t).aemeasurable,
    (measurable_snapshot active 0).aemeasurable, ?_⟩
  have hEq : snapshot (d := d) active t ∘ StationaryFirstMerge.moveOrigin (-t) = snapshot active 0 := by
    funext cfg
    simpa only [zero_add, Function.comp_apply] using snapshot_translate active 0 t cfg
  calc
    _ = ((StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)).map
        (StationaryFirstMerge.moveOrigin (-t))).map (snapshot active t) := by rw [hp.map_eq]
    _ = _ := by rw [Measure.map_map (measurable_snapshot active t) hp.measurable, hEq]

/-- One common time translation preserves the whole joint trajectory law. -/
theorem trajectory_law_stationary {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate)
    (active : Bool) (h : ℝ) :
    (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)).map
      (fun cfg t => snapshot active (t + h) cfg) =
    (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)).map
      (fun cfg t => snapshot active t cfg) := by
  have hp := StationaryFirstMerge.moveOrigin_preserving d hr (BoundaryInputs.routingParameter active) h
  have hm : Measurable (fun cfg : StationaryFirstMerge.Configuration d => fun t : ℝ => snapshot active t cfg) :=
    measurable_pi_iff.mpr (measurable_snapshot active)
  have hEq : (fun cfg : StationaryFirstMerge.Configuration d => fun t : ℝ => snapshot active (t + h) cfg) =
      (fun cfg t => snapshot active t cfg) ∘ StationaryFirstMerge.moveOrigin h := by
    funext cfg t
    have ht := snapshot_translate active (t + h) (-h) cfg
    simpa only [add_neg_cancel_right, neg_neg, Function.comp_apply] using ht.symm
  rw [hEq, ← Measure.map_map hm hp.measurable, hp.map_eq]

theorem unit_workload (times : ℤ → ℝ) (offset t : ℝ) :
    MarkedWorkload.workload
      ((CanonicalDeparture.points times).map (fun s : ℝ => (s + offset, (1 : ℝ≥0)))) t =
      TailCoupling.bilateralWorkload (fun i => times i + offset) (fun i => times i + offset + 1) t := by
  have hm : Measurable (fun s : ℝ => (s + offset, (1 : ℝ≥0))) :=
    (measurable_id.add_const offset).prodMk measurable_const
  have hMeasure : (CanonicalDeparture.points times).map (fun s : ℝ => (s + offset, (1 : ℝ≥0))) =
      countingMeasure (fun i : ℤ => Sum.inr (times i + offset, (1 : ℝ≥0))) := by
    rw [CanonicalDeparture.points, Measure.map_sum hm.aemeasurable]
    simp only [Measure.map_dirac' hm, countingMeasure, eventMeasure, Sum.elim_inr]
  rw [hMeasure]
  change essSup _ _ = _
  rw [MarkedWorkload.essSup_countingMeasure _ _ (MarkedWorkload.measurable_remaining t)]
  rfl

end ButterflyQueues.BoundarySnapshot
