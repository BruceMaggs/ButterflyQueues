module
public import ButterflyQueues.PSQuasiReversibility
public import ButterflyQueues.PSReplayCoupling
public import ButterflyQueues.LCFSFiniteReconstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.UnitResidualWork
abbrev State := List NNReal

def work (s : State) : ℝ := s.sum

theorem measurable_sum : Measurable (List.sum : State → NNReal) := by
  have h := (FiniteListFold.measurable_fold (fun a b : NNReal => a + b)
    (show Measurable (fun p : NNReal × NNReal => p.1 + p.2) from by fun_prop)).comp
      (show Measurable (fun s : State => ((0 : NNReal), s)) from measurable_const.prodMk measurable_id)
  change Measurable (fun s : State => s.foldl (fun a b : NNReal => a + b) 0) at h
  simpa only [← List.sum_eq_foldl] using h

theorem measurable_work : Measurable work := measurable_coe_nnreal_real.comp measurable_sum

theorem sum_complement (s : State) (hu : PSRegularTrace.UnitBound s) :
    s.sum + (s.map LCFSStackReversal.complement).sum = (s.length : NNReal) := by
  induction s with
  | nil => simp
  | cons r rest ih =>
      have hr := hu r (by simp)
      have hRest := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      have hc : r + LCFSStackReversal.complement r = 1 := by
        rw [LCFSStackReversal.complement, ite_eq_left hr, add_tsub_cancel_of_le hr]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        r + rest.sum + (LCFSStackReversal.complement r + (rest.map LCFSStackReversal.complement).sum) =
            (r + LCFSStackReversal.complement r) + (rest.sum + (rest.map LCFSStackReversal.complement).sum) := by ac_rfl
        _ = (rest.length : NNReal) + 1 := by rw [hc, hRest]; ac_rfl

theorem work_lcfs_flip (s : State) (hu : PSRegularTrace.UnitBound s) :
    work s + work (LCFSStackReversal.flip s) = (s.length : ℝ) := by
  have h := congrArg NNReal.toReal (sum_complement s hu)
  simpa only [NNReal.coe_add, NNReal.coe_natCast, work, LCFSStackReversal.flip] using h

theorem work_ps_flip (s : State) (hu : PSRegularTrace.UnitBound s) :
    work s + work (PSRegularTrace.flip s) = (s.length : ℝ) := by
  have hs : (PSRegularTrace.flip s).sum = (s.map LCFSStackReversal.complement).sum := by
    simp only [PSRegularTrace.flip, List.map_reverse, List.sum_reverse]
  change (s.sum : ℝ) + ((PSRegularTrace.flip s).sum : ℝ) = _
  rw [hs]
  exact work_lcfs_flip s hu

theorem work_le_length (s : State) (hu : PSRegularTrace.UnitBound s) : work s ≤ s.length := by
  have h := work_lcfs_flip s hu
  have hp : 0 ≤ work (LCFSStackReversal.flip s) := NNReal.coe_nonneg _
  linarith

theorem driven_sum (arrivals : List NNReal) (clock : NNReal) (ps lcfs : State)
    (hg : PSNormalization.Good ps) (hw : ps.sum = lcfs.sum) (endpoint : NNReal) :
    (PSArrivalReplay.driven clock ps arrivals endpoint).sum =
      (LCFSArrivalReplay.driven clock lcfs arrivals endpoint).sum := by
  induction arrivals generalizing clock ps lcfs with
  | nil =>
      simp only [PSArrivalReplay.driven, LCFSArrivalReplay.driven,
        PSServiceDynamics.sum_serve _ _ hg.1, LCFSResidualStack.sum_serve, hw]
  | cons t rest ih =>
      simp only [PSArrivalReplay.driven, LCFSArrivalReplay.driven]
      apply ih t _ _
      · exact ⟨PSServiceDynamics.arrive_ordered _ hg.1 hg.2,
          PSArrivalDynamics.run_unit_bound hg.2 (fun _ => t - clock) 1⟩
      · simp only [PSServiceDynamics.arrive, LCFSResidualStack.arrive, List.sum_append,
          List.sum_singleton, List.sum_cons, PSServiceDynamics.sum_serve _ _ hg.1,
          LCFSResidualStack.sum_serve, hw]
        ac_rfl

theorem reconstruct_sum (T : NNReal) (μ : Measure ℝ) :
    (PSFiniteReconstruction.reconstruct T μ).sum = (LCFSFiniteReconstruction.reconstruct T μ).sum := by
  unfold PSFiniteReconstruction.reconstruct LCFSFiniteReconstruction.reconstruct
  exact driven_sum _ 0 [] [] (by simp [PSNormalization.Good, PSRegularTrace.UnitBound]) rfl T
end ButterflyQueues.UnitResidualWork