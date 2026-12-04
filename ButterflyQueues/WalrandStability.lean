module
public import ButterflyQueues.RandomFiniteCoupling
public import ButterflyQueues.BoundaryProtocol

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ButterflyQueues.WalrandStability
open Butterfly

abbrev Configuration := RandomFiniteCoupling.Configuration

/-- The stationary comparison process is specified independently of an
initial distribution. Its coordinates are the queue workloads. -/
structure Stationary (d : ℕ) where
  Sample : Type
  [measurableSpace : MeasurableSpace Sample]
  measure : Measure Sample
  [probability : IsProbabilityMeasure measure]
  state : ℝ → Sample → Arc d → ℝ
  measurable_state : ∀ t, Measurable (state t)
  invariant : ∀ t, IdentDistrib (state t) (state 0) measure measure

attribute [instance] Stationary.measurableSpace Stationary.probability

/-- A concrete finite-start protocol, together with its initial law and
convergence to the separately specified stationary process. -/
structure Finite (d : ℕ) (ν : Measure (Configuration d)) (reference : Stationary d) where
  Sample : Type
  [measurableSpace : MeasurableSpace Sample]
  measure : Measure Sample
  [probability : IsProbabilityMeasure measure]
  initial : Sample → Configuration d
  initial_law : MeasurePreserving initial measure ν
  state : ℝ → Sample → Arc d → ℝ
  measurable_state : ∀ t, Measurable (state t)
  converges : TendstoInDistribution state atTop (reference.state 0) (fun _ => measure) reference.measure

attribute [instance] Finite.measurableSpace Finite.probability

noncomputable def emptyReference (d : ℕ) : Stationary d where
  Sample := Unit
  measure := Measure.dirac ()
  state _ _ := 0
  measurable_state _ := measurable_const
  invariant _ := IdentDistrib.refl measurable_const.aemeasurable

noncomputable def interiorReference (d : ℕ) (hd : 0 < d) {rate : ℝ≥0} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : Stationary d where
  Sample := (JointStationaryNetwork.network d hd hr hp hp' hLoad).base.Sample
  measure := (JointStationaryNetwork.network d hd hr hp hp' hLoad).base.measure
  state := JointStationaryNetwork.snapshot (JointStationaryNetwork.network d hd hr hp hp' hLoad)
  measurable_state := JointStationaryNetwork.measurable_snapshot _
  invariant := JointStationaryNetwork.snapshot_identDistrib _

noncomputable def endpointReference (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (active : Bool) :
    Stationary d where
  Sample := StationaryFirstMerge.Configuration d
  measure := StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)
  probability := StationaryFirstMerge.law_probability d hr _
  state := BoundarySnapshot.snapshot active
  measurable_state := BoundarySnapshot.measurable_snapshot active
  invariant := BoundarySnapshot.snapshot_identDistrib hr active

noncomputable def interior (d : ℕ) (hd : 0 < d) {rate : ℝ≥0} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    Finite d ν (interiorReference d hd hr hp hp' hLoad) where
  Sample := (RandomFiniteCoupling.network d hd hr hp hp' hLoad ν).Noise
  measure := (RandomFiniteCoupling.network d hd hr hp hp' hLoad ν).noiseLaw
  initial := (RandomFiniteCoupling.network d hd hr hp hp' hLoad ν).initial
  initial_law := RandomFiniteCoupling.network_initial_law d hd hr hp hp' hLoad ν
  state := FiniteStationaryCoupling.protocolSnapshot (RandomFiniteCoupling.network d hd hr hp hp' hLoad ν).toConstruction
  measurable_state := FiniteStationaryCoupling.measurable_protocolSnapshot _
  converges := RandomFiniteCoupling.protocol_continuous_tendstoInDistribution d hd hr hp hp' hLoad ν

noncomputable def endpoint (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    Finite d ν (endpointReference d hr active) where
  Sample := BoundaryProtocol.Noise d
  measure := BoundaryProtocol.law rate active ν
  probability := BoundaryProtocol.law_probability hr active ν
  initial := Prod.fst
  initial_law := BoundaryProtocol.initial_law hr active ν
  state := BoundaryProtocol.snapshot active
  measurable_state := BoundaryProtocol.measurable_snapshot active
  converges := BoundaryProtocol.continuous_tendstoInDistribution hr hRate active ν

noncomputable def finiteRoutingLaw (d : ℕ) (p : unitInterval) : Measure (FiniteTraffic.Routing d) :=
  Measure.infinitePi (fun _ : Fin d => Measure.infinitePi (fun _ : Address d =>
    Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)))

instance finiteRoutingLaw_probability (d : ℕ) (p : unitInterval) : IsProbabilityMeasure (finiteRoutingLaw d p) := by
  unfold finiteRoutingLaw
  infer_instance

noncomputable def zeroInput (d : ℕ) (p : unitInterval)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] : Finite d ν (emptyReference d) where
  Sample := Configuration d × FiniteTraffic.Routing d
  measure := ν.prod (finiteRoutingLaw d p)
  initial := Prod.fst
  initial_law := measurePreserving_fst
  state := FiniteTraffic.snapshot
  measurable_state := FiniteTraffic.measurable_snapshot
  converges := by
    have h := FiniteTraffic.continuous_tendstoInDistribution d (ν.prod (finiteRoutingLaw d p))
    refine ⟨h.forall_aemeasurable, measurable_const.aemeasurable, ?_⟩
    have hLimit :
        (⟨(ν.prod (finiteRoutingLaw d p)).map (fun _ => (0 : Arc d → ℝ)), inferInstance⟩ :
          ProbabilityMeasure (Arc d → ℝ)) =
        ⟨(Measure.dirac ()).map (fun _ : Unit => (0 : Arc d → ℝ)), inferInstance⟩ := by
      apply Subtype.ext
      simp
    have hT := h.tendsto
    rw [hLimit] at hT
    exact hT

noncomputable def zeroDimension (ν : Measure (Configuration 0)) [IsProbabilityMeasure ν] :
    Finite 0 ν (emptyReference 0) where
  Sample := Configuration 0
  measure := ν
  initial := id
  initial_law := MeasurePreserving.id ν
  state _ _ := 0
  measurable_state _ := measurable_const
  converges := by
    apply tendstoInDistribution_of_identDistrib (0 : ℝ)
    · intro t
      exact IdentDistrib.refl measurable_const.aemeasurable
    · refine ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, ?_⟩
      simp [emptyReference]

/-- This definition has no initial-state or initial-law argument. -/
noncomputable def reference (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : Stationary d :=
  if hd : 0 < d then
    if hr : 0 < rate then
      if hp : 0 < (p : ℝ) then
        if hp' : (p : ℝ) < 1 then interiorReference d hd hr hp hp' hLoad
        else endpointReference d hr true
      else endpointReference d hr false
    else emptyReference d
  else emptyReference d

/-- The protocol uses the interior construction, deterministic-routing
construction, or finite-traffic construction according to its parameters. -/
noncomputable def network (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    Finite d ν (reference d rate p hLoad) := by
  unfold reference
  split_ifs with hd hr hp hp'
  · exact interior d hd hr hp hp' hLoad ν
  · have hOne : (p : ℝ) = 1 := le_antisymm p.property.2 (le_of_not_gt hp')
    have hRate : (rate : ℝ) < 1 := by simpa only [hOne, sub_self, max_eq_left zero_le_one, mul_one] using hLoad
    exact endpoint d hr hRate true ν
  · have hZero : (p : ℝ) = 0 := le_antisymm (le_of_not_gt hp) p.property.1
    have hRate : (rate : ℝ) < 1 := by simpa only [hZero, sub_zero, max_eq_right zero_le_one, mul_one] using hLoad
    exact endpoint d hr hRate false ν
  · exact zeroInput d p ν
  · have hZero : d = 0 := by omega
    subst d
    exact zeroDimension ν

noncomputable def stationaryLaw (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : Measure (Arc d → ℝ) :=
  (reference d rate p hLoad).measure.map ((reference d rate p hLoad).state 0)

instance stationaryLaw_probability (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    IsProbabilityMeasure (stationaryLaw d rate p hLoad) := by
  unfold stationaryLaw
  infer_instance

/-- Stability in Walrand's sense for the joint FIFO workload state:
convergence from every probability law on finite initial configurations to
one stationary law, including zero input, deterministic routes and d = 0. -/
theorem continuous_tendstoInDistribution (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    TendstoInDistribution (network d rate p hLoad ν).state atTop
      ((reference d rate p hLoad).state 0) (fun _ => (network d rate p hLoad ν).measure)
      (reference d rate p hLoad).measure :=
  (network d rate p hLoad ν).converges

theorem invariant_law (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (t : ℝ) :
    (reference d rate p hLoad).measure.map ((reference d rate p hLoad).state t) =
      stationaryLaw d rate p hLoad :=
  ((reference d rate p hLoad).invariant t).map_eq

theorem network_initial_law (d : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (network d rate p hLoad ν).initial (network d rate p hLoad ν).measure ν :=
  (network d rate p hLoad ν).initial_law

end ButterflyQueues.WalrandStability
