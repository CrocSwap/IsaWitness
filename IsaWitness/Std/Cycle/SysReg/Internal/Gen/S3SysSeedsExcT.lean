module

public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRunT
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK

/-!
# Generator seed: exception entry at the call

`AArch64_TakeException` is never descended into by the sys-closure generator (stop list); this seed closes a call
to it from l6-2's `takeException_ext_runOK2`, leaving its premises (target EL, entry kind, no PA, no FAR) as side
goals at the call site, recorded open when not decided there.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

theorem okS.ArmFull.Functions.AArch64_TakeException {W : Footprint} {sX : State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (hTarget : ∀ u, ExecInvW W sX u → el = 1#2 ∨ (el = 2#2 ∧ (Regime.el2Enabled u).1 = true))
    (hKindL : EntryLivenessKindExt rec.exceptype)
    (hNoPa : rec.pavalid = false)
    (hNoFar : Exception.reportsFar rec.exceptype = false)
    (hNoWritesFar : (ExceptionClass.ofException rec.exceptype).writesFar = false) :
    Ps W sX (AArch64_TakeException el rec ret off) :=
  fun u h => takeException_ext_runOK2 hFp ha64 h el rec ret off (hTarget u h) hKindL hNoPa hNoFar hNoWritesFar

end

#print axioms okS.ArmFull.Functions.AArch64_TakeException

end IsaWitness.Std.Cycle.Proof.SysGen
