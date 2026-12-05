module
public import ButterflyQueues.PacketCountAccounting
public import ButterflyQueues.LCFSStationaryTails
public import ButterflyQueues.LCFSPhysicalPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSFinitePopulation
open BilateralRenewal FiniteCountingWindows

def arrival (μ : Measure ℝ) (first : ℤ) (n : ℕ) : ℝ :=
  anchor (PoissonSourceDecoder.decode μ).1 (first + (n : ℤ)) - (PoissonSourceDecoder.decode μ).2

def lifetimeDeparture (μ : Measure ℝ) (first : ℤ) (n : ℕ) : ℝ :=
  LCFSSourcePaths.departure (anchor (PoissonSourceDecoder.decode μ).1) (first + (n : ℤ)) -
    (PoissonSourceDecoder.decode μ).2

def population (μ : Measure ℝ) (first : ℤ) (t : ℝ) : ENNReal :=
  PacketCountAccounting.population (arrival μ first) (lifetimeDeparture μ first) t

theorem measurable_arrival (first : ℤ) (n : ℕ) : Measurable (fun μ => arrival μ first n) := by
  unfold arrival
  exact (((measurable_anchor (first + (n : ℤ))).comp
    (measurable_fst.comp PoissonSourceDecoder.measurable_decode)).sub
      (measurable_snd.comp PoissonSourceDecoder.measurable_decode))

theorem measurable_lifetimeDeparture (first : ℤ) (n : ℕ) : Measurable (fun μ => lifetimeDeparture μ first n) := by
  unfold lifetimeDeparture
  have hAnchors : Measurable (fun μ => anchor (PoissonSourceDecoder.decode μ).1) :=
    measurable_pi_iff.mpr (fun i => (measurable_anchor i).comp
      (measurable_fst.comp PoissonSourceDecoder.measurable_decode))
  exact ((LCFSSourcePaths.measurable_departure (first + (n : ℤ))).comp hAnchors).sub
    (measurable_snd.comp PoissonSourceDecoder.measurable_decode)

theorem measurable_population (first : ℤ) (t : ℝ) : Measurable (fun μ => population μ first t) := by
  unfold population PacketCountAccounting.population
  exact Measurable.tsum (fun n => Measurable.ite
    ((measurableSet_le (measurable_arrival first n) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_lifetimeDeparture first n))) measurable_const measurable_const)

theorem departure_points (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hf : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop) (first : ℤ) :
    natMeasure (lifetimeDeparture μ first) = natMeasure (LCFSStationaryTails.replay μ first) := by
  rw [LCFSStationaryTails.replay_points μ hμ hf first]
  unfold natMeasure LCFSEmptyDepartures.replay
  rw [Measure.map_sum (show Measurable (fun t : ℝ => t + -(PoissonSourceDecoder.decode μ).2) from
    measurable_id.add measurable_const).aemeasurable]
  simp only [Measure.map_dirac, lifetimeDeparture, sub_eq_add_neg]

/-- Physical finite-start LCFS occupation and chronological output
counts obey conservation, although completion ranks change identities. -/
theorem conservation (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hf : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop)
    (first : ℤ) (t : ℝ) :
    population μ first t + natMeasure (LCFSStationaryTails.replay μ first) (Iic t) =
      natMeasure (arrival μ first) (Iic t) := by
  rw [← departure_points μ hμ hf first]
  apply PacketCountAccounting.conservation
  intro n
  exact sub_le_sub_right (LCFSSourcePaths.departure_gt_arrival _ _).le _

theorem tsum_int_nonnegative (f : ℤ → ENNReal) (hZero : ∀ i, i < 0 → f i = 0) :
    (∑' i : ℤ, f i) = ∑' n : ℕ, f (n : ℤ) := by
  have h := LCFSEmptyRoot.sum_int_of_negative_zero
    (fun i : ℤ => f i • (Measure.dirac () : Measure Unit))
    (fun i hi => by rw [hZero i hi, zero_smul])
  have hMass := congrArg (fun μ : Measure Unit => μ univ) h
  simpa only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply_of_mem (mem_univ ()),
    smul_eq_mul, mul_one] using hMass

theorem finite_population_live (μ : Measure ℝ) (first : ℤ) (t : ℝ) :
    population μ first t = ∑' n : ℕ,
      LCFSPhysicalPopulation.live (PoissonSourceDecoder.decode μ).1 ((PoissonSourceDecoder.decode μ).2 + t)
        ((n : ℤ) + first) := by
  unfold population PacketCountAccounting.population arrival lifetimeDeparture LCFSPhysicalPopulation.live
  apply tsum_congr
  intro n
  rw [add_comm (n : ℤ) first]
  have hCond (a b phase : ℝ) : (a - phase ≤ t ∧ t < b - phase) ↔ (a ≤ phase + t ∧ phase + t < b) := by
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  simp only [hCond]

/-- Every finite-start queue eventually has exactly the physical
stationary LCFS population on the supplied original Poisson source. -/
theorem ae_eventual_population {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ first : ℤ, ∀ᶠ t : ℝ in atTop,
      population μ first t = ((ConcreteLCFSNode.state t (LCFSOnPoissonSource.realize μ)).length : ENNReal) := by
  filter_upwards [LCFSPoissonReplay.ae_regular hr hRate, LCFSPoissonTails.ae_future hr] with μ hμ hf
  intro first
  obtain ⟨root, hRoot, he⟩ := LCFSFutureEmpty.exists_future_empty
    (anchor (PoissonSourceDecoder.decode μ).1) (anchor_monotone _) hμ.2.1 hμ.2.2 first
  filter_upwards [eventually_ge_atTop (anchor (PoissonSourceDecoder.decode μ).1 root - (PoissonSourceDecoder.decode μ).2)]
    with t ht
  have hClock : anchor (PoissonSourceDecoder.decode μ).1 root ≤ (PoissonSourceDecoder.decode μ).2 + t := by linarith
  have hZero : ∀ i : ℤ, i < 0 →
      LCFSPhysicalPopulation.live (PoissonSourceDecoder.decode μ).1 ((PoissonSourceDecoder.decode μ).2 + t)
        (i + first) = 0 := by
    intro i hi
    have hd := LCFSEmptyRoot.earlier_departure_le _ hμ.2.1 root he (show i + first < root by omega)
    unfold LCFSPhysicalPopulation.live
    rw [ite_eq_right (fun hp => not_lt_of_ge (hd.trans hClock) hp.2)]
  rw [finite_population_live, ← tsum_int_nonnegative _ hZero]
  change (∑' i : ℤ, LCFSPhysicalPopulation.live (PoissonSourceDecoder.decode μ).1
    ((PoissonSourceDecoder.decode μ).2 + t) ((Equiv.addRight first) i)) = _
  rw [(Equiv.addRight first).tsum_eq (LCFSPhysicalPopulation.live (PoissonSourceDecoder.decode μ).1
    ((PoissonSourceDecoder.decode μ).2 + t))]
  obtain ⟨j, hj⟩ := LCFSStationaryStack.exists_bracket (PoissonSourceDecoder.decode μ).1 hμ.2.1 hf
    ((PoissonSourceDecoder.decode μ).2 + t)
  have hPhysical := LCFSPhysicalPopulation.population_at_bracket (PoissonSourceDecoder.decode μ).1
    hμ.1 hf hμ.2.1 hμ.2.2 _ j hj
  rw [LCFSPhysicalPopulation.packetSum_eq_live] at hPhysical
  exact hPhysical.symm

/-- The first nonnegative source arrival gives the actual time-zero
empty-start queue comparison, with no conditioning on initial emptiness. -/
theorem ae_fifo_comparison {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ k : ℕ,
      FifoInitialState.departure (arrival μ 1) 0 k ≤ LCFSStationaryTails.replay μ 1 k := by
  have hg := (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae (PoissonSourceDecoder.ae_good hr)
  filter_upwards [hg, LCFSPoissonTails.ae_fifo_comparison hr hRate] with μ hGood hCompare
  have hFirst : 0 ≤ anchor (PoissonSourceDecoder.decode μ).1 1 - (PoissonSourceDecoder.decode μ).2 := by
    have hPhase := hGood.2.1.2
    rw [show (1 : ℤ) = 0 + 1 by omega, anchor_succ, anchor_zero, zero_add]
    exact sub_nonneg.mpr hPhase
  intro k
  have h := hCompare 1 0 (by simpa only [add_zero] using hFirst) k
  simp only [add_zero, fifoDepartureTime_coe] at h
  rw [FifoInitialState.empty_eq]
  exact WithTop.coe_le_coe.mp h
end ButterflyQueues.LCFSFinitePopulation
