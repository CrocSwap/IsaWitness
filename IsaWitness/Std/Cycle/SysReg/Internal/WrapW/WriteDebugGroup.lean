module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCaseDebug
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public theorem wrapWrite_debug_group {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hD : TdccOnAt W sX) (hDbg : NotDbgTempxtEnc op0 op1 crn crm op2) :
    op0 = 2 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  rintro rfl
  exact wrapWrite_debug hFp ha64 hWd hT hP hS op1 crn crm op2 t ht hAG hD hDbg

end IsaWitness.Std.Cycle.Proof.SysGen
