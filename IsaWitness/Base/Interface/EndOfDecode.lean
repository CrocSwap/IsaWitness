/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.Run

@[expose] public noncomputable section

/-!
# The end-of-decode check (BTI)

Every A64 decode ends with `__ArmCertEndOfDecode`: without FEAT_BTI it does nothing (`eod_off`);
with FEAT_BTI, in AArch64, it is the branch-target check (`eod_on_btc`), which takes the
branch-target exception exactly when `btiFault` holds (`btc_run`, `bteAt_run`). `bind_ok` peels one
bind of a known run; proofs inside large model bodies use it, never `simp` over the whole body.
-/
open IsaWitness.ModelIface.Model
set_option autoImplicit false
namespace IsaWitness.Std
open IsaWitness.ModelIface
set_option autoImplicit false

/-- The model's `Halted ()` at register file `r`. -/
@[expose]
def haltedAt (r : Regs) : Bool :=
  let e :=
      Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29 (BitVec.slice
          (Register.MDCCSR_EL0.get r) 29 2)
  !((_get_EDSCR_Type_STATUS e == 0b000001#6) || (_get_EDSCR_Type_STATUS e == 0b000010#6))

@[expose]
def pcBits (s : State) : BitVec 52 := Sail.BitVec.extractLsb s.regs._PC 51 0

@[expose]
def btiFault (s : State) : Bool :=
  Register.InGuardedPage.get s.regs && s.regs.PSTATE.BTYPE != 0b00#2 &&
      !Register.BTypeCompatible.get s.regs &&
    !haltedAt s.regs

noncomputable def bteAt : SailM Unit := do
  let pc ← ThisInstrAddr 64
  AArch64_BranchTargetException (Sail.BitVec.extractLsb pc 51 0)

end IsaWitness.Std
