module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgCuts
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDbgPass
public import IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- All op0=2 writes in the D332 scope. The two DCC transfers trap under TDCC. -/
public theorem wrapWrite_debug {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (_hT : EL3SysTrapsAt W sX) (_hP : PerfOffAt W sX) (_hS : SpmOffAt W sX)
    (op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 2 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hD : TdccOnAt W sX) (hDbg : NotDbgTempxtEnc 2 op1 crn crm op2) :
    GT W sX (AArch64_SysRegWrite 2 op1 crn crm op2 t) := by
  by_cases ho : op1 = 0 ∧ crn = 1 ∧ crm = 0 ∧ op2 = 4
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
    exact wrapDbg_oslar hFp ha64 hWd hD t ht
  by_cases ht5 : op1 = 3 ∧ crn = 0 ∧ crm = 5 ∧ op2 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := ht5
    exact wrapDbg_tx hFp ha64 hWd hD t ht
  by_cases ht4 : op1 = 3 ∧ crn = 0 ∧ crm = 4 ∧ op2 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := ht4
    exact wrapDbg_dtr hFp ha64 hWd hD t ht
  by_cases ht8 : op1 = 1 ∧ crn = 7 ∧ crm = 8 ∧ op2 = 6
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := ht8
    exact wrapDbg_tr8 hFp ha64 hWd hD t ht
  by_cases ht9 : op1 = 1 ∧ crn = 7 ∧ crm = 9 ∧ op2 = 6
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := ht9
    exact wrapDbg_tr9 hFp ha64 hWd hD t ht
  unfold NotDbgTempxtEnc at hDbg
  apply wrapWrite_dbg_pass hWd op1 crn crm op2 t ht hAG
  all_goals simp only [← Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq] <;> grind

end IsaWitness.Std.Cycle.Proof.SysGen
