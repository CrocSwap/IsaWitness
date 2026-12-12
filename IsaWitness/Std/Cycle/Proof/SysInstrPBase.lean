/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SysInstrUndefDefs
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.BtiStep

/-! # SYS dispatch in the error-census form (burn-5, D402 / D407)

`GP W x m` (`SysGen.GP`, in `S3SysGenP`): from every `ExecInvP W x` state, `m` runs in the census shape of
`SysInstrErrors`' non-terminal arm. Combinators (`gp_ite`, `gp_iteC`) and the leaves that need no translation fact: the Undefined branches
(`gp_of_undef`), the unallocated fallback (`gp_unalloc`) and GCSSS1 (`gp_gcsss1`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysOpsU
open IsaWitness.Std.Cycle.Proof.SysOpsW
export IsaWitness.Std.Cycle.Proof.SysGen (GP gp_undef_at gp_eoi)
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem gp_ite {α : Type} {c : Prop} [Decidable c] {p q : SailM α} (hp : GP W sX p) (hq : GP W sX q) :
    GP W sX (if c then p else q) := fun s hs => by
  split
  · exact hp s hs
  · exact hq s hs

theorem gp_iteC {α : Type} {c : Prop} [Decidable c] {p q : SailM α} (hp : c → GP W sX p) (hq : GP W sX q) :
    GP W sX (if c then p else q) := fun s hs => by
  split
  · rename_i hc; exact hp hc s hs
  · exact hq s hs

/-- A branch raising Undefined at the unchanged state. -/
theorem gp_of_undef {α : Type} {m : SailM α} (h : UndefAtW W sX m) : GP W sX m := fun s hs => by
  rw [h s hs.1]; exact gp_undef_at hs rfl

/-- The unallocated system-instruction fallback (`read = false`, outside CRn 11/15): Undefined after draw bumps. -/
theorem gp_unalloc (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (h11 : crn ≠ 11#4) (h15 : crn ≠ 15#4) :
    GP W sX (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t) := fun s hs => by
  rw [Decode.unallocatedSysRegWrite_el0 op0 op1 op2 crn crm t s ((cycleExecReady_iff s).1 hs.1.1.1.1).1.user h11 h15]
  exact gp_undef_at hs (BtiStep.bumpsState_regs _ _)

/-- **GCSSS1 at EL0** (GCS off): `EndOfInstruction` at the unchanged state. -/
theorem gp_gcsss1 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1) :
    GP W sX (GCSSS1_SysOpsWrite_5eb47650d9a586f4 el op0 op1 crn op2 crm t) := fun s hs' => by
  have hs := hs'.1
  have hel := el0_beq (el0_of_strong hs)
  have hel0 : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_strong hs
  obtain ⟨v, hv⟩ := x_read_ok t ht s
  have heq : GCSSS1_SysOpsWrite_5eb47650d9a586f4 el op0 op1 crn op2 crm t s =
      .error (.User (.Error_ExceptionTaken ())) s := by
    unfold GCSSS1_SysOpsWrite_5eb47650d9a586f4
    refine (bind_ok rfl).trans ?_
    refine (ite_throw_pos (e := _) hel ?_)
    refine (bind_ok hv).trans ?_
    unfold ArmFull.Functions.GCSSS1
    refine (bind_ok rfl).trans ?_
    refine (bind_ok (by rw [hel0]; exact gcsEnabled_el0_at hs hg)).trans ?_
    exact bind_err rfl
  rw [heq]; exact gp_eoi hel0

end

end IsaWitness.Std.Cycle.Proof.SysOpsU
