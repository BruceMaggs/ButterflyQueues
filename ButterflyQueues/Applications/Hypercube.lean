module
public import ButterflyQueues.HypercubeFifoSimulation
public import ButterflyQueues.BypassPSLayer
public import ButterflyQueues.BypassPoissonBoundary
public import ButterflyQueues.BypassFiniteStationaryLimits
public import ButterflyQueues.BypassFirstPopulationConversion
public import ButterflyQueues.BypassPSBoundaryCoupling
public import ButterflyQueues.BypassStationaryExpectation
public import ButterflyQueues.BypassStationaryRelabel
public import ButterflyQueues.BypassBitRotation
public import ButterflyQueues.BypassPositiveSource
public import ButterflyQueues.BypassOrdinaryHistory
public import ButterflyQueues.BypassNativeFifoHistory
public import ButterflyQueues.BypassPoissonFifoLimits
public import ButterflyQueues.BypassPhysicalObservations
public import ButterflyQueues.BypassFirstMeanComparison
public import ButterflyQueues.BypassWiredPrefixAccounting
public import ButterflyQueues.BypassWiredOrdinaryHistory
public import ButterflyQueues.BypassWiredNativeFifoHistory
public import ButterflyQueues.BypassWiredSymmetry
public import ButterflyQueues.BypassDrivenFifoHistory
public import ButterflyQueues.BypassExtendedSources
public import ButterflyQueues.BypassFirstStepDecomposition
public import ButterflyQueues.BypassWiredPoissonFifoLimits
public import ButterflyQueues.BypassWiredPhysicalObservations
public import ButterflyQueues.BypassStationaryPrefix
public import ButterflyQueues.HypercubeMeanReduction
public import ButterflyQueues.BypassPSPortRewire
public import ButterflyQueues.BypassPSTailLimits
public import ButterflyQueues.BypassFirstObservationTransport
public import ButterflyQueues.BypassStationaryRecurrence
public import ButterflyQueues.BypassDegeneratePaths
public import ButterflyQueues.HypercubeStationaryFifo
set_option linter.style.header false

/-!
# Stationary FIFO bounds for the hypercube

Straight butterfly ports have zero service time; diagonal ports have unit
service time. Under λp < 1, `HypercubeStationaryFifo.per_edge_bound` proves
λp/(1−λp) per outgoing directed edge, and `per_node_bound` proves
dλp/(1−λp) per node. Zero traffic, deterministic routing, and dimension zero
are included. Real-expectation versions also prove integrability.

The proof constructs the stationary mixed FIFO process, preserves its
Poisson/iid-routing input law, compares actual PS-fed FIFO tails, and proves
the stationary prefix recurrence without an extra straight-load condition.
See `docs/HYPERCUBE.md` for the theorem map and reusable components.
-/
