import ButterflyQueues.Queueing.SlottedBypass
open ButterflyQueues SlottedTime SlottedBypassRounding
noncomputable section

def bypassQuarterSlots : Clock := ⟨4, by decide⟩
def bypassHalfRouting : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

-- Already eligible packets do not wait another slot after local transfers.
example : upper bypassQuarterSlots 0 = 0 := upper_zero _
example : upper bypassQuarterSlots (1 / 4) = 1 / 4 := by
  apply upper_of_aligned
  exact ⟨1, by norm_num [bypassQuarterSlots]⟩
example : upper bypassQuarterSlots (3 / 8) = 1 / 2 := by
  norm_num [upper, Clock.down, bypassQuarterSlots]
example : upper bypassQuarterSlots (-1 / 8) = 0 := by
  norm_num [upper, Clock.down, bypassQuarterSlots]

-- No extra straight-port load condition: external rates can exceed one.
example : ((3 / 2 : NNReal) : ℝ) * bypassHalfRouting < 1 := by
  norm_num [bypassHalfRouting]
example : SlottedHypercubeBounds.edgeBound (3 / 2) bypassHalfRouting bypassQuarterSlots =
    105 / 32 := by
  norm_num [SlottedHypercubeBounds.edgeBound, Hypercube.edgeBound,
    bypassHalfRouting, bypassQuarterSlots, Clock.width]
example (d : ℕ) : SlottedHypercubeBounds.nodeBound d 5 0 bypassQuarterSlots = 0 := by
  simp [SlottedHypercubeBounds.nodeBound]

example (d : ℕ) (r : Butterfly.Routing d) (a : Butterfly.ExternalArrivals d)
    (stage : Fin d) (v : Butterfly.Address d) (n : ℕ) :
    physicalSwitch bypassQuarterSlots (r stage v)
      (physicalArrivals bypassQuarterSlots d r a stage.val (Nat.le_of_lt stage.isLt) v) true n =
    round bypassQuarterSlots (BypassFifoNetwork.departures r a (stage, v, true) n) :=
  diagonal_departures _ _ _ _ _ _ _

-- Generic conditional APIs; the completed network is in Applications.SlottedHypercube.
#check SlottedBypassPopulation.mean_population_le
#check SlottedHypercubeBounds.per_edge_of_stationary_coupling
#check SlottedHypercubeBounds.per_node_of_edge_bounds
