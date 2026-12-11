/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadKit
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadKit
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR

/-! S3 `Call.sys` read of `TPIDRRO_EL0` (one register per module: split of `S3SysCounterRead` for the 60 s budget). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

variable {W : Footprint} {sX : IsaWitness.Std.State}

/-! ## `TPIDRRO_EL0` -/

private theorem tpidrro_ptR (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (el : BitVec 2) (t : BitVec 5) :
    PtR W sX (fun _ => True) (TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t.toNat) := by
  unfold TPIDRRO_EL0_SysRegRead_914a0b925fac624e
  dsimp only
  ptr_solve hW ha64

private theorem autoGenRead_tpidrro' (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 13#4 3#3 0#4 t s = TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs4 : AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs5 : AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 13#4 3#3 0#4 t s =
      (do TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegRead__seg5; rfl
  unfold AArch64_AutoGen_SysRegRead
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, hs5, ↓reduceIte]
  cases TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t s <;> rfl

/-- `MRS Xt, TPIDRRO_EL0` as `Call.sys`: an EL2 FGT trap or the read-only thread pointer into `Xt`. -/
theorem sysRead_tpidrro_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.sys (.read 3 3 13 0 3 t.toNat)).run :=
  pt_sysRead_generic 3 3 13 0 3 3#2 3#3 13#4 3#3 0#4 t (by sysRead_reduce) fun el =>
    pt_iff.2 fun u hI => by
      rw [autoGenRead_tpidrro']; exact tpidrro_ptR hW ha64 el t u hI trivial

#print axioms sysRead_tpidrro_pt

end

end IsaWitness.Std.Cycle.Proof
