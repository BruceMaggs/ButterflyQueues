import ButterflyQueues.Queueing.Slotted
import ButterflyQueues.Applications.SlottedButterfly
open ButterflyQueues ButterflyQueues.SlottedTime
noncomputable section

def unitSlots : Clock := ⟨1, by decide⟩
def quarterSlots : Clock := ⟨4, by decide⟩

-- Actual boundary conventions, including a negative time in the two-sided model.
example : unitSlots.width = 1 := by norm_num [Clock.width, unitSlots]
example : quarterSlots.width = 1 / 4 := by norm_num [Clock.width, quarterSlots]
example : quarterSlots.down (3 / 8) = 1 / 4 := by
  norm_num [Clock.down, quarterSlots]
example : quarterSlots.next (3 / 8) = 1 / 2 := by
  norm_num [Clock.next, Clock.down, Clock.width, quarterSlots]
example : quarterSlots.next 0 = 1 / 4 := by
  norm_num [Clock.next, Clock.down, Clock.width, quarterSlots]
example : quarterSlots.next (-1 / 8) = 0 := by
  norm_num [Clock.next, Clock.down, Clock.width, quarterSlots]

-- A one-slot input perturbation is paid once across the whole network.
example {d : ℕ} (a : TailCoupling.Inputs d) (r : Fin d → TailCoupling.Marks d)
    (level : ℕ) (hl : level ≤ d) (v : Butterfly.Address d) (n : ℕ) :
    FifoPrefixAccounting.arrivals (slottedInputs quarterSlots a) r level hl v n ≤
      FifoPrefixAccounting.arrivals a r level hl v n + quarterSlots.width :=
  (slotted_cut_sandwich quarterSlots a r level hl v n).2


def halfRouting : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
theorem halfLoad : ((1 / 2 : NNReal) : ℝ) * max (halfRouting : ℝ) (1 - (halfRouting : ℝ)) < 1 := by
  norm_num [halfRouting]

-- Numeric public bound, with the actual canonical stationary process.
example (j : Fin 2) (v : Butterfly.Address 2) :
    SlottedFifoButterfly.expected (SlottedFifoButterfly.canonical 1 (1 / 2) halfRouting halfLoad quarterSlots) 0 j v ≤
      ENNReal.ofReal (41 / 48 : ℝ) := by
  have h := SlottedFifoButterfly.queue_size_bound 1 (1 / 2) halfRouting halfLoad quarterSlots
    (phase := 0) (by norm_num) (by norm_num [Clock.width, quarterSlots]) j v
  norm_num [CanonicalFifoButterfly.bound, halfRouting, Clock.width, quarterSlots] at h ⊢
  exact h

-- All zero-traffic and deterministic-routing applications require no extra
-- stationarity or input-law hypotheses.
example (k : ℕ) (c : Clock) (p : unitInterval) (j : Fin (k + 1)) (v : Butterfly.Address (k + 1)) :
    SlottedFifoButterfly.expected (SlottedFifoButterfly.canonical k 0 p (by simp) c) 0 j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound 0 p) := by
  simpa using SlottedFifoButterfly.queue_size_bound k 0 p (by simp) c (by norm_num) c.width_pos j v

example (k : ℕ) (c : Clock) (rate : NNReal) (hRate : (rate : ℝ) < 1)
    (j : Fin (k + 1)) (v : Butterfly.Address (k + 1)) :
    SlottedFifoButterfly.expected (SlottedFifoButterfly.canonical k rate 0 (by simpa using hRate) c) 0 j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate 0 + 3 * (rate : ℝ) * c.width / 2) :=
  SlottedFifoButterfly.queue_size_bound k rate 0 (by simpa using hRate) c (by norm_num) c.width_pos j v

example (k : ℕ) (c : Clock) (rate : NNReal) (hRate : (rate : ℝ) < 1)
    (j : Fin (k + 1)) (v : Butterfly.Address (k + 1)) :
    SlottedFifoButterfly.expected (SlottedFifoButterfly.canonical k rate 1 (by simpa using hRate) c) 0 j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate 1 + 3 * (rate : ℝ) * c.width / 2) :=
  SlottedFifoButterfly.queue_size_bound k rate 1 (by simpa using hRate) c (by norm_num) c.width_pos j v

#check SlottedFifoButterfly.certified_queue_size_bound
#check SlottedFifoButterfly.input_and_routing_law
#check SlottedFifoButterfly.driving_sources_eq_records
#check SlottedFifoButterfly.phase_average_queue_size_bound
#check SlottedFifoButterfly.downstream_queue_size_bound
#check SlottedFifoButterfly.real_queue_size_bound
