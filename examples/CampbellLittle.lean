import ButterflyQueues.Queueing.CampbellLittle
open MeasureTheory
open ButterflyQueues

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (process : MarkedCampbell.StationaryPackets Ω μ) :
    IsProbabilityMeasure process.palmDuration :=
  process.palmDuration_probability

#check MarkedCampbell.StationaryPackets.campbell
#check MarkedCampbell.StationaryPackets.little_law
