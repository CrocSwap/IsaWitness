/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen

/-! Terminal-call bind rules for the two dispatchers, as the generator meets them inside `AArch64_SysRegRead`/
`Write`: the dispatcher ends in `ExecW` (`okT`), so the code after it runs in weak mode. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem ge_sysRegRead_autoGen_bind {ε β : Type} (ctx : SysRegCtx W sX) (hOpen : OpenRootsOK W sX)
    (hUnalloc : UnallocOK W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) {k : Unit → SailME ε β}
    (hk : ∀ v, GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (k v)) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegRead el op0 op1 CRn op2 CRm t) >>= k) :=
  ge_bind (ge_monadLift (okT.ArmFull.Functions.AArch64_AutoGen_SysRegRead ctx hOpen hUnalloc el op0 op1 CRn op2
    CRm t ht)) hk (fun _ h => h)

theorem ge_sysRegWrite_autoGen_bind {ε β : Type} (ctx : SysRegCtx W sX) (hOpen : OpenRootsOK W sX)
    (hUnalloc : UnallocOK W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) {k : Unit → SailME ε β}
    (hk : ∀ v, GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (k v)) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) >>= k) :=
  ge_bind (ge_monadLift (okT.ArmFull.Functions.AArch64_AutoGen_SysRegWrite ctx hOpen hUnalloc el op0 op1 CRn op2
    CRm t ht)) hk (fun _ h => h)

end
end IsaWitness.Std.Cycle.Proof.SysGen
