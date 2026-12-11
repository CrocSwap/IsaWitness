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

/-! S3 `Call.sys` read of `CNTFRQ_EL0` (one register per module: split of `S3SysCounterRead` for the 60 s budget). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

variable {W : Footprint} {sX : IsaWitness.Std.State}

/-! ## `CNTFRQ_EL0` -/

private theorem cntfrq_ptR (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (el : BitVec 2) (t : BitVec 5) :
    PtR W sX (fun _ => True) (CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 el 3#2 3#3 14#4 0#3 0#4 t.toNat) := by
  unfold CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5
  dsimp only
  ptr_solve hW ha64

private theorem autoGenRead_cntfrq (el : BitVec 2) (t : Int) (s : IsaWitness.Std.State) :
    AArch64_AutoGen_SysRegRead el 3#2 3#3 14#4 0#3 0#4 t s =
      CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 el 3#2 3#3 14#4 0#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 14#4 0#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 14#4 0#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 14#4 0#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 14#4 0#3 0#4 t s =
      (do CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 el 3#2 3#3 14#4 0#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegRead__seg3; rfl
  unfold AArch64_AutoGen_SysRegRead
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, ↓reduceIte]
  cases CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 el 3#2 3#3 14#4 0#3 0#4 t s <;> rfl

/-- `MRS Xt, CNTFRQ_EL0` as `Call.sys`: an EL1 / EL2 access trap or the frequency into `Xt`. -/
theorem sysRead_cntfrq_pt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (t : BitVec 5) :
    Pt W sX (Call.sys (.read 3 3 14 0 0 t.toNat)).run :=
  pt_sysRead_generic 3 3 14 0 0 3#2 3#3 14#4 0#3 0#4 t (by sysRead_reduce) fun el =>
    pt_iff.2 fun u hI => by
      rw [autoGenRead_cntfrq]; exact cntfrq_ptR hW ha64 el t u hI trivial

#print axioms sysRead_cntfrq_pt

end

end IsaWitness.Std.Cycle.Proof
