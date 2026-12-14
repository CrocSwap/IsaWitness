/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Arch.S3ReachCfg
set_option autoImplicit false

/-- [F] (D899): `ReachExec` from an `EdesrZero` + `BttNotReset` state preserves `MDSCR_EL1`
and `PMUSERENR_EL0`. -/
class Facts : Prop where
  reachExec_mdscr_pmu : ∀ {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32},
    EdesrZero s.regs → BttNotReset s.regs →
    ReachExec s sF sX drawn w →
    sX.regs.bank_BitVec_64 .MDSCR_EL1 = s.regs.bank_BitVec_64 .MDSCR_EL1 ∧
    sX.regs.bank_BitVec_64 .PMUSERENR_EL0 = s.regs.bank_BitVec_64 .PMUSERENR_EL0

end IsaWitness.ModelIface.Arch.S3ReachCfg
