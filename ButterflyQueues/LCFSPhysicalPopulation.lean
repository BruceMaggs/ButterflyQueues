module
public import ButterflyQueues.LCFSPopulationCut
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSPhysicalPopulation
open BilateralRenewal LCFSContinuingExplorer LCFSPacketParser LCFSStationaryPackets

def live (gaps : Gaps) (T : ℝ) (i : ℤ) : ℝ≥0∞ :=
  if anchor gaps i ≤ T ∧ T < LCFSSourcePaths.departure (anchor gaps) i then 1 else 0

theorem packetSum_eq_live (gaps : Gaps) (T : ℝ) :
    LittleLaw.packetSum LittleLaw.presentAtZero (packets (gaps, T)) = ∑' i : ℤ, live gaps T i := by
  classical
  unfold LittleLaw.packetSum
  apply tsum_congr
  intro i
  rw [LCFSPalmLaw.packets_eq, Sum.elim_inr]
  have hd : (LCFSPalmLaw.duration gaps i : ℝ) = LCFSSourcePaths.departure (anchor gaps) i - anchor gaps i := by
    unfold LCFSPalmLaw.duration LCFSSourcePaths.departure
    simp only [NNReal.coe_natCast]
    ring
  unfold LittleLaw.presentAtZero live
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hd]
  have hc : (-(LCFSSourcePaths.departure (anchor gaps) i - anchor gaps i) < anchor gaps i - T ∧ anchor gaps i - T ≤ 0) ↔
      anchor gaps i ≤ T ∧ T < LCFSSourcePaths.departure (anchor gaps) i := by
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  simp only [hc]

theorem sum_range_indicator (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (∑ i ∈ Finset.range N, if P i then (1 : ℝ≥0∞) else 0) =
      (((List.range N).filter (fun i => decide (P i))).length : ℝ≥0∞) := by
  rw [Finset.sum_boole]
  congr 1
/-- At an empty replay origin, only the allocated finite source prefix
can contribute to the two-sided population at the observation cut. -/
theorem live_sum_prefix (gaps : Gaps)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1) :
    (∑' i : ℤ, live gaps T i) =
      ∑ id ∈ Finset.range (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1,
        if T < LCFSSourcePaths.departure (anchor gaps) (id : ℤ) then (1 : ℝ≥0∞) else 0 := by
  classical
  let N := (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1
  let S : Finset ℤ := (Finset.range N).image (fun id : ℕ => (id : ℤ))
  have hSupport (i : ℤ) (hi : i ∉ S) : live gaps T i = 0 := by
    by_cases hNeg : i < 0
    · have hd := LCFSEmptyRoot.earlier_departure_le (anchor gaps) hStable 0 hEmpty hNeg
      rw [anchor_zero] at hd
      simp only [live, not_lt_of_ge (hd.trans hT), and_false, ite_false]
    · have hCast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
      have hNot : ¬anchor gaps i ≤ T := by
        intro ha
        have hId := (LCFSPopulationCut.arrival_before_cut_iff gaps n T hBefore hAfter i.toNat).mp (by rwa [hCast])
        apply hi
        exact Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr hId, hCast⟩
      simp only [live, hNot, false_and, ite_false]
  rw [tsum_eq_sum hSupport]
  change (∑ i ∈ (Finset.range N).image (fun id : ℕ => (id : ℤ)), live gaps T i) = _
  rw [Finset.sum_image (g := fun id : ℕ => (id : ℤ)) (fun a _ b _ he => Int.ofNat_injective he)]
  apply Finset.sum_congr rfl
  intro id hid
  have hArr := (LCFSPopulationCut.arrival_before_cut_iff gaps n T hBefore hAfter id).mpr (Finset.mem_range.mp hid)
  simp only [live, hArr, true_and]

/-- Physical queue population equals the marked packet occupation,
including the packet in service, at every nonnegative observation after
an actual empty root. -/
theorem population_at_empty_root (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (T : ℝ) (hT : 0 ≤ T) :
    ((LCFSStationaryStack.current gaps T).length : ℝ≥0∞) =
      LittleLaw.packetSum LittleLaw.presentAtZero (packets (gaps, T)) := by
  classical
  obtain ⟨n, hBefore, hAfter⟩ := LCFSObservationCut.exists_straddling gaps hGaps hFuture T hT
  rw [packetSum_eq_live, live_sum_prefix gaps hStable hEmpty n T hT hBefore hAfter,
    sum_range_indicator, LCFSPopulationCut.current_length_prefix gaps hGaps hStable hEmpty hClears n T hBefore hAfter]

theorem live_rebase (gaps : Gaps) (root : ℤ) (T : ℝ) (i : ℤ) :
    live (LCFSRebase.rebase gaps root) (T - anchor gaps root) i = live gaps T (i + root) := by
  unfold live
  rw [LCFSRebase.anchor_eq, LCFSSourcePaths.departure_translate, LCFSSourcePaths.departure_relabel]
  dsimp only
  have hc : (anchor gaps (i + root) + -anchor gaps root ≤ T - anchor gaps root ∧
      T - anchor gaps root < LCFSSourcePaths.departure (anchor gaps) (i + root) + -anchor gaps root) ↔
      (anchor gaps (i + root) ≤ T ∧ T < LCFSSourcePaths.departure (anchor gaps) (i + root)) := by
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  simp only [hc]

theorem packetSum_rebase (gaps : Gaps) (root : ℤ) (T : ℝ) :
    LittleLaw.packetSum LittleLaw.presentAtZero (packets (LCFSRebase.rebase gaps root, T - anchor gaps root)) =
      LittleLaw.packetSum LittleLaw.presentAtZero (packets (gaps, T)) := by
  rw [packetSum_eq_live, packetSum_eq_live]
  simp_rw [live_rebase]
  exact (Equiv.addRight root).tsum_eq (live gaps T)

/-- The actual two-sided queue population is exactly its marked packet
occupation. The empty replay origin is selected from its finite past. -/
theorem population_at_bracket (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (T : ℝ) (i : ℤ) (hBracket : LCFSStationaryStack.Bracket gaps T i) :
    ((LCFSStationaryStack.current gaps T).length : ℝ≥0∞) =
      LittleLaw.packetSum LittleLaw.presentAtZero (packets (gaps, T)) := by
  let root := i - (LCFSPastReset.distance (anchor gaps) i : ℤ)
  have hRoot : TwoSidedFifo.waiting (anchor gaps) root = 0 := LCFSPastReset.distance_spec _ hStable i
  have hRootTime : anchor gaps root ≤ T :=
    (anchor_monotone gaps (show root ≤ i by dsimp only [root]; omega)).trans hBracket.1
  have hRootNew : TwoSidedFifo.waiting (anchor (LCFSRebase.rebase gaps root)) 0 = 0 := by
    rw [LCFSRebase.waiting_eq, zero_add]
    exact hRoot
  have hp := population_at_empty_root (LCFSRebase.rebase gaps root) (fun j => hGaps (j + root))
    (LCFSRebase.future gaps hFuture root) (LCFSRebase.stable gaps hStable root) hRootNew
    (LCFSRebase.clears gaps hClears root) (T - anchor gaps root) (sub_nonneg.mpr hRootTime)
  rwa [LCFSRebase.current_eq gaps root i T hBracket, packetSum_rebase] at hp
end ButterflyQueues.LCFSPhysicalPopulation
