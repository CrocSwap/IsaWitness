/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.BrbRead
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.WrapReadKit
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead10
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead11
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite

namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

theorem agr_hit9 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegRead__seg6 el op0 op1 crn op2 crm t = pure true)
    (h7 : AArch64_AutoGen_SysRegRead__seg7 el op0 op1 crn op2 crm t = pure true)
    (h8 : AArch64_AutoGen_SysRegRead__seg8 el op0 op1 crn op2 crm t = pure true)
    (h9 : AArch64_AutoGen_SysRegRead__seg9 el op0 op1 crn op2 crm t = h)
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  exact hr

def ReadBrbNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  op0 = 2 ∧ op1 = 1 ∧ crn = 8 ∧ 0 ≤ crm ∧ crm ≤ 15 ∧
  (op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6)

theorem autoGenRead_noOk_of_brb {W : Footprint} {sX : State} {E : State → Prop}
    (op0 op1 crn crm op2 t : Int) (hp : ReadBrbNoOk op0 op1 crn crm op2) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  exact noOk_of_el0_undef (IsaWitness.ModelIface.Step.SysReg.Brb.read_undefined
    op0 op1 crn crm op2 t hp)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
