# Butterfly application

Import `ButterflyQueues.Applications.Butterfly`.
All declaration names below have prefix `ButterflyQueues.`.

## Model and public results

There are two separate unbounded FIFO output queues per switch. Jobs have
unit work and transmissions have unit capacity. First-level switches have
independent Poisson external sources of rate `lambda`. Each local arrival
chooses the crossed port with probability `p` and the straight port with
probability `1-p`, independently. This is local arrival order rather than a
fixed global packet-identity routing sequence.

For `lambda >= 0`, `0 <= p <= 1`, and `lambda * max(p, 1-p) < 1`,
`CanonicalFifoButterfly.queue_size_bound` proves that the stationary expected
total population at each switch, including jobs in service, is at most

```
lambda*p/(1-lambda*p) + lambda*(1-p)/(1-lambda*(1-p)).
```

Every positive service dimension is covered (written as `k+1`).
`real_queue_size_bound` gives the ordinary real expectation and
`integrable_population` proves integrability.
`WalrandStability.continuous_tendstoInDistribution` supplies convergence from
the supported finite initial distributions to a stationary workload law
independent of that initial distribution. It is a concrete butterfly theorem,
not a general G/G/1 network stability result. Consult `WalrandStability.network`
and `Configuration` for the finite-state protocol model.

## Proof navigation

| Step | Implementation |
| --- | --- |
| Labelled block decomposition | [ButterflyDecomposition](../ButterflyQueues/ButterflyDecomposition.lean) |
| Actual PS port mean and independent Poisson output laws | [PSAuxiliarySwitch](../ButterflyQueues/PSAuxiliarySwitch.lean), [PSAuxiliaryLayer](../ButterflyQueues/PSAuxiliaryLayer.lean) |
| Wiring and downstream source laws | [PSPoissonMerges](../ButterflyQueues/PSPoissonMerges.lean) |
| Concrete FIFO-to-PS prefix comparison | [PSFirstPrefixConversion](../ButterflyQueues/PSFirstPrefixConversion.lean) |
| Original routed-input law on the PS sample space | [PSFifoObservationTransport](../ButterflyQueues/PSFifoObservationTransport.lean) |
| Downstream routing coupling and stationary limits | [PSBoundaryRouting](../ButterflyQueues/PSBoundaryRouting.lean), [PSPhysicalTailLimits](../ButterflyQueues/PSPhysicalTailLimits.lean) |
| Stationary prefix inequality and recurrence | [PSGlobalPopulationObservations](../ButterflyQueues/PSGlobalPopulationObservations.lean), [StationaryPrefixRecurrence](../ButterflyQueues/StationaryPrefixRecurrence.lean) |
| Per-switch bound and boundary cases | [CanonicalFifoButterfly](../ButterflyQueues/CanonicalFifoButterfly.lean), [FifoButterflyRealBound](../ButterflyQueues/FifoButterflyRealBound.lean), [BoundaryFirstMean](../ButterflyQueues/BoundaryFirstMean.lean) |
| Finite-start convergence | [WalrandStability](../ButterflyQueues/WalrandStability.lean) |
| Physical external-packet durations and Little identities | [JourneyPalmMean](../ButterflyQueues/JourneyPalmMean.lean) |

The network comparison discipline is PS. The finite number of initially
present PS jobs is handled by adjusted departure tails, and bounded
observations are transferred through the stationary coupling before removing
cutoffs. The proof uses the butterfly decomposition and symmetry, without a
general product-form theorem. The single-queue PS workload-mean calculation
reuses a verified LCFS reference; the former LCFS *network comparison* is
absent from the public bound's audited proof dependencies.

The zero-traffic system is genuinely empty. At deterministic-routing
endpoints the active queues satisfy `lambda < 1`; the inactive queues are
empty. No stability claim is made at the excluded load-one boundary.
