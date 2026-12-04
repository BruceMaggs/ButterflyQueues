module
public import ButterflyQueues.StationaryWorkloadLaw
public import ButterflyQueues.RoutedFifoRecursion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ButterflyQueues.StationaryButterflyStep
open Butterfly
open TailCoupling

variable {dimension : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def queueArrival (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : GoodSample input stage) (address : Address dimension) (port : Bool) (i : ℤ) : ℝ :=
  (merged input stage pair.val.1 address).time (BilateralSelection.index (pair.val.2 address) port i)

theorem measurable_queueArrival (input : Input dimension Ω μ) (stage : Fin dimension)
    (address : Address dimension) (port : Bool) (i : ℤ) :
    Measurable (fun pair : GoodSample input stage => queueArrival input stage pair address port i) := by
  have hLabel : Measurable (fun pair : GoodSample input stage =>
      BilateralSelection.index (pair.val.2 address) port i) :=
    BilateralSelection.measurable_index _ (fun j =>
    (measurable_pi_apply j).comp
      ((measurable_pi_apply address).comp (measurable_snd.comp measurable_subtypeVal))) port i
  have hResult := BilateralSelection.measurable_integer_eval
    (fun pair : GoodSample input stage => (merged input stage pair.val.1 address).time)
    (fun j => (measurable_merged input stage address j).comp (measurable_fst.comp measurable_subtypeVal))
    _ hLabel
  have hFunction : (fun pair : GoodSample input stage =>
      (merged input stage pair.val.1 address).time
        (BilateralSelection.index (pair.val.2 address) port i)) =
      (fun pair => queueArrival input stage pair address port i) := by funext pair; rfl
  rw [hFunction] at hResult
  exact hResult

theorem queueArrival_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (h : ℝ) (pair : GoodSample input stage) (address : Address dimension) (port : Bool) (i : ℤ) :
    queueArrival input stage (goodTimeShift input stage h pair) address port i =
      queueArrival input stage pair address port
        (i + outputOffset input stage h pair.val address port) + h := by
  change (merged input stage (input.timeShift h pair.val.1) address).time
      (BilateralSelection.index
        (StationaryRouting.shift (pair.val.2 address) (offset input stage h pair.val.1 address)) port i) = _
  rw [merged_covariance]
  rw [BilateralSelection.index_shift _ _ _ (pair.property address port).1
    (BilateralSelection.recurs_shift _ _ _ (pair.property address port).1)]
  rfl

/-- Stationary *joint queue workload* law for an actual downstream extension,
derived from its constructed time shift and routed FIFO outputs. -/
theorem queueWorkloads_identDistrib [IsProbabilityMeasure μ]
    (input : Input dimension Ω μ) (stage : Fin dimension) (p : unitInterval)
    (hFull : ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair) (t : ℝ) :
    IdentDistrib
      (fun pair : GoodSample input stage => fun q : Address dimension × Bool =>
        bilateralWorkload (queueArrival input stage pair q.1 q.2)
          (indexedOutput input stage pair.val q.1 q.2) t)
      (fun pair : GoodSample input stage => fun q : Address dimension × Bool =>
        bilateralWorkload (queueArrival input stage pair q.1 q.2)
          (indexedOutput input stage pair.val q.1 q.2) 0)
      (goodLaw input stage p) (goodLaw input stage p) := by
  have hInclusion : Measurable (fun pair : GoodSample input stage => pair.val) :=
    measurable_subtypeVal
  have hDep (q : Address dimension × Bool) (i : ℤ) :
      Measurable (fun pair : GoodSample input stage => indexedOutput input stage pair.val q.1 q.2 i) := by
    exact (measurable_indexedOutput input stage q.1 q.2 i).comp hInclusion
  exact joint_bilateralWorkload_identDistrib
    (fun (pair : GoodSample input stage) (q : Address dimension × Bool) => queueArrival input stage pair q.1 q.2)
    (fun (pair : GoodSample input stage) (q : Address dimension × Bool) => indexedOutput input stage pair.val q.1 q.2)
    (fun q i => measurable_queueArrival input stage q.1 q.2 i)
    hDep
    (goodTimeShift input stage)
    (fun h => (regularOutputInput input stage p hFull).preserving h)
    (fun h pair q => outputOffset input stage h pair.val q.1 q.2)
    (fun h pair q i => queueArrival_covariance input stage h pair q.1 q.2 i)
    (fun h pair q i => indexedOutput_covariance input stage pair.val h q.1 q.2
      (pair.property q.1 q.2).1 i) t

noncomputable def queueWorkload (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : GoodSample input stage) (t : ℝ) (q : Address dimension × Bool) : ℝ≥0∞ :=
  bilateralWorkload (queueArrival input stage pair q.1 q.2)
    (indexedOutput input stage pair.val q.1 q.2) t

theorem queueWorkload_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (h t : ℝ) (pair : GoodSample input stage) (q : Address dimension × Bool) :
    queueWorkload input stage (goodTimeShift input stage h pair) (t + h) q =
      queueWorkload input stage pair t q := by
  have hA : queueArrival input stage (goodTimeShift input stage h pair) q.1 q.2 =
      fun i => queueArrival input stage pair q.1 q.2
        (i + outputOffset input stage h pair.val q.1 q.2) + h :=
    funext (fun i => queueArrival_covariance input stage h pair q.1 q.2 i)
  have hD : indexedOutput input stage (goodTimeShift input stage h pair).val q.1 q.2 =
      fun i => indexedOutput input stage pair.val q.1 q.2
        (i + outputOffset input stage h pair.val q.1 q.2) + h :=
    funext (fun i => indexedOutput_covariance input stage pair.val h q.1 q.2
      (pair.property q.1 q.2).1 i)
  dsimp only [queueWorkload]
  rw [hA, hD]
  exact bilateralWorkload_covariance _ _ _ h t

theorem measurable_queueWorkload (input : Input dimension Ω μ) (stage : Fin dimension)
    (t : ℝ) (q : Address dimension × Bool) :
    Measurable (fun pair : GoodSample input stage => queueWorkload input stage pair t q) := by
  have hInclusion : Measurable (fun pair : GoodSample input stage => pair.val) := measurable_subtypeVal
  exact measurable_bilateralWorkload _ _
    (fun i => measurable_queueArrival input stage q.1 q.2 i)
    (fun i => (measurable_indexedOutput input stage q.1 q.2 i).comp hInclusion) t

noncomputable def selectedArrivalStream (a : TwoSidedMerge.Stream) (marks : ℤ → Bool)
    (port : Bool) (hRec : BilateralSelection.Recurs marks port) : TwoSidedMerge.Stream where
  time i := a.time (BilateralSelection.index marks port i)
  ordered := a.ordered.comp (BilateralSelection.index_strictMono marks port hRec).monotone
  locallyFinite lo hi := (a.locallyFinite lo hi).preimage
    (BilateralSelection.index_strictMono marks port hRec).injective.injOn
  past t := by
    obtain ⟨j, hj⟩ := a.past t
    let n := (-j).toNat
    let k := Nat.nth (fun r : ℕ => marks (-1 - (r : ℤ)) = port) n
    have hMem : marks (-1 - (k : ℤ)) = port := Nat.nth_mem_of_infinite hRec.2 n
    obtain ⟨i, hi⟩ := BilateralSelection.index_surjective marks port (-1 - (k : ℤ)) hMem
    refine ⟨i, ?_⟩
    rw [hi]
    apply lt_of_le_of_lt (a.ordered ?_) hj
    have hK : n ≤ k := (Nat.nth_strictMono hRec.2).id_le n
    have hN := Int.self_le_toNat (-j)
    dsimp [n] at hK
    omega
  future t := by
    obtain ⟨j, hj⟩ := a.future t
    let n := j.toNat
    let k := Nat.nth (fun r : ℕ => marks (r : ℤ) = port) n
    have hMem : marks (k : ℤ) = port := Nat.nth_mem_of_infinite hRec.1 n
    obtain ⟨i, hi⟩ := BilateralSelection.index_surjective marks port (k : ℤ) hMem
    refine ⟨i, ?_⟩
    rw [hi]
    apply lt_of_lt_of_le hj (a.ordered ?_)
    have hK : n ≤ k := (Nat.nth_strictMono hRec.1).id_le n
    have hN := Int.self_le_toNat j
    dsimp [n] at hK
    omega

theorem queueWorkload_ne_top (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : GoodSample input stage) (t : ℝ) (q : Address dimension × Bool) :
    queueWorkload input stage pair t q ≠ ⊤ := by
  exact bilateralWorkload_ne_top
    (selectedArrivalStream (merged input stage pair.val.1 q.1) (pair.val.2 q.1) q.2
      (pair.property q.1 q.2).1)
    (indexedOutput input stage pair.val q.1 q.2)
    (regularOutput input stage pair q.1 q.2).ordered t

end ButterflyQueues.StationaryButterflyStep
