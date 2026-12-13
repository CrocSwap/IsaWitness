module
public import IsaWitness.Chip.GB10.VheWitness
public meta import ArmFull.Defs
public meta import IsaWitness.Chip.GB10.VheWitness
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Chip IsaWitness.Chip.GB10
def ids : List IdRegister := [.aidr, .mpidr, .ctr, .dczid, .aa64dfr0, .aa64dfr1, .aa64dfr2, .aa64isar0, .aa64isar1,
  .aa64isar2, .aa64isar3, .aa64mmfr0, .aa64mmfr1, .aa64mmfr2, .aa64mmfr3, .aa64mmfr4, .aa64pfr0, .aa64pfr1, .aa64pfr2,
  .aa64smfr0, .aa64zfr0, .aa64afr0, .aa64afr1]
#eval show IO Unit from do
  let c := witnessCore
  IO.println s!"FEATURES"
  for i in List.range 259 do
    let f := Feature_of_num i
    IO.println s!"{repr f}|{(c.implemented f).getD vheWitnessChoices.unmeasuredFeature.value}"
  IO.println s!"IDS"
  for r in ids do
    IO.println s!"{repr r}|{repr (c.idRegister r)}"
  let m := c.microarchitecture
  IO.println s!"PA|{repr m.physicalAddressBits}"
  IO.println s!"SVE|{repr m.maxSveVectorBits}"
  IO.println s!"SME|{repr m.maxSmeVectorBits}"
  IO.println s!"DEBUG|{repr (m.debugResources.map fun d => (d.breakpoints, d.watchpoints, d.contextAwareBreakpoints))}"
  IO.println s!"PMU|{repr m.pmuEventCounterCounts}"
  IO.println s!"ZB|{repr c.zeroBlockLogWords}"
  IO.println s!"SCR|{repr gb10.firmware.scrEl3}"
  IO.println s!"PE|{witnessPe.val}"
