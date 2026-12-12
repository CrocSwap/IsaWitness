module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Rest
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Key4
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Key5
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Key6
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Key7
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Key8
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.Crn12Key9

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Dispatch CRn 12 after excluding the four D335 encodings. -/
public theorem wrapWrite_crn12 {W : Footprint} {sX : State} (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (_hT : EL3SysTrapsAt W sX) (_hP : PerfOffAt W sX) (_hS : SpmOffAt W sX)
    (op1 crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0)
      (integer_subrange op1 2 0) (integer_subrange 12 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (h0 : ((op1 == 0) && (op2 == 3) && (crm == 8)) = false)
    (h1 : ((op1 == 0) && (op2 == 3) && (crm == 12)) = false)
    (h2 : ((op1 == 0) && (op2 == 4) && (crm == 12)) = false)
    (h3 : ((op1 == 6) && (op2 == 4) && (crm == 12)) = false) :
    GT W sX (AArch64_SysRegWrite 3 op1 12 crm op2 t) := by
  by_cases h4 : ((op1 == 4) && (op2 == 7) && (crm == 11)) = true
  ·
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
    exact wrapWrite_crn12_key4 _hFp _ha64 t ht

  by_cases h5 : ((op1 == 0) && (op2 == 6) && (crm == 12)) = true
  ·
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
    exact wrapWrite_crn12_key5 t ht

  by_cases h6 : ((op1 == 0) && (op2 == 7) && (crm == 12)) = true
  ·
    simp only [Bool.and_eq_true, beq_iff_eq] at h6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
    exact wrapWrite_crn12_key6 t ht

  cases hr : (((op1 == 6) || (op1 == 4) || (op1 == 0)) && (op2 == 2) && (crm == 0)) with
  | true =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨h, rfl⟩, rfl⟩ := hr
    rcases h with (rfl | rfl) | rfl
    · exact wrapWrite_crn12_key9 t ht
    · exact wrapWrite_crn12_key8 t ht
    · exact wrapWrite_crn12_key7 t ht
  | false =>
    exact wrapWrite_crn12_rest hWd op1 crm op2 t ht hAG h0 h1 h2 h3 (Bool.eq_false_iff.mpr h4) (Bool.eq_false_iff.mpr h5) (Bool.eq_false_iff.mpr h6) hr

end IsaWitness.Std.Cycle.Proof.SysGen
