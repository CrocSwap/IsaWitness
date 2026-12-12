module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCrn12

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- CRn 12 case for the write dispatcher under the D335 program restriction. -/
public theorem wrapWrite_gic12 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hGic : ¬ (op0 = 3 ∧ crn = 12 ∧ ((op1 = 0 ∧ op2 = 3 ∧ (crm = 8 ∨ crm = 12)) ∨ ((op1 = 0 ∨ op1 = 6) ∧ op2 = 4 ∧ crm = 12)))) :
    op0 = 3 → crn = 12 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  rintro rfl rfl
  refine wrapWrite_crn12 hFp ha64 hWd hT hP hS op1 crm op2 t ht hAG ?_ ?_ ?_ ?_ <;>
    (apply Bool.eq_false_iff.mpr
     intro h
     simp only [Bool.and_eq_true, beq_iff_eq] at h
     obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
     exact (hGic (by decide)).elim)

end IsaWitness.Std.Cycle.Proof.SysGen
