module
public import ButterflyQueues.PSBusyTermination
public import ButterflyQueues.LCFSArrivalMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSBusyCount
open BilateralRenewal

def forward (g : Gaps) : ℕ → ℝ := fun i => (g (i : ℤ) : ℝ)
def count (g : Gaps) : ℕ := LCFSSourcePaths.busyCount (anchor g) 0

theorem measurable_count : Measurable count := LCFSArrivalMean.measurable_count

theorem event_at_count (gaps : Gaps) (hc : ∃ n, LCFSSourcePaths.Clears (anchor gaps) 0 n)
    (hp : ∀ i : ℤ, 0 < gaps i) : forward gaps ∈ PSPoissonBusyInput.busyEvent (count gaps - 1) := by
  let N := count gaps
  have hn : 0 < N := LCFSSourcePaths.busyCount_positive _ _
  have hs := LCFSSourcePaths.busyCount_spec (anchor gaps) 0 hc
  apply PSBusyTermination.busyEvent_of_first_clearing (N - 1) _ (fun i => by exact_mod_cast hp (i : ℤ))
  · intro k hk hkm
    have hb := hs.2 k hk (by dsimp [N, count] at *; omega)
    simpa only [anchor_zero, anchor_nat, zero_add, PSBusyTermination.epoch, forward] using hb
  · have hN : N - 1 + 1 = N := by omega
    have hReal : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN
    have hb := hs.1
    simp only [LCFSSourcePaths.departure, anchor_zero, zero_add] at hb
    change (N : ℝ) ≤ anchor gaps (N : ℤ) at hb
    simpa only [hN, anchor_nat, PSBusyTermination.epoch, forward, Nat.cast_add, Nat.cast_one, hReal] using hb

theorem ae_event_count {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (m : ℕ) :
    ∀ᵐ g ∂EquilibriumExponential.gapProcessLaw rate,
      forward g ∈ PSPoissonBusyInput.busyEvent m ↔ count g = m + 1 := by
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate,
    EquilibriumExponential.gaps_ae_positive hr] with g hc hp
  have he := event_at_count g (hc 0) hp
  have hn : 0 < count g := LCFSSourcePaths.busyCount_positive _ _
  constructor
  · intro hm
    have hEq : m = count g - 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (PSBusyTermination.busyEvents_disjoint hne) hm he
    omega
  · intro hm
    have hEq : count g - 1 = m := by omega
    rwa [hEq] at he

theorem event_mass {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) (PSPoissonBusyInput.busyEvent m) =
      EquilibriumExponential.gapProcessLaw rate {g | count g = m + 1} := by
  rw [← (PSBusyTermination.forward_source_preserving hr).map_eq,
    Measure.map_apply (PSBusyTermination.forward_source_preserving hr).measurable
      (PSPoissonBusyInput.measurableSet_busyEvent m)]
  apply measure_congr
  filter_upwards [ae_event_count hr hRate m] with g hg
  exact hg
end ButterflyQueues.PSBusyCount