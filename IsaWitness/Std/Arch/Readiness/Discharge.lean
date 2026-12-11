/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Readiness
public import IsaWitness.Std.Model.Readiness.Pac

public section

open ArmFull

namespace IsaWitness.Std

set_option autoImplicit false

/-- The decode latch is independent of the hardware and encoding predicates
supplied by the typed census. -/
theorem CensusReady.setSEE {r : Regs} (ready : CensusReady r) (see : Int) :
    CensusReady (Register.SEE.set see r) :=
  ⟨ready.debugResources, ready.pmuCounters, ready.paMax, ready.zeroBlock,
    ready.brbeRecords, ready.rmeDependencies,
    ⟨ready.encoding.res0Walk, ready.encoding.mairEncodings, ready.encoding.gptConfig, ready.encoding.realmEL2⟩⟩

theorem pacTxSZ_setSEE {r : Regs} (ready : PacTxSZWellFormed r) (see : Int) :
    PacTxSZWellFormed (Register.SEE.set see r) := ready


end IsaWitness.Std
