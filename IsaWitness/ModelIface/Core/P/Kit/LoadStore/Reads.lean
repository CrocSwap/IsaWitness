/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.P.Model.Agree

@[expose] public section

/-! # LOAD/STORE kit: what the load/store programs read

`ldstReads`: the general registers, the BTI reads, and the system state the EL0 access descriptor
(security
state, MPAM), the SP alignment check (SCTLR of the EL0 regime) and the SPE tail read. `SysEq`
collects the
equalities two register files agreeing on `ldstReads` give, and `ldst_agree` proves a function of
the
registers takes equal values on them. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.Mem
open IsaWitness.Std
open IsaWitness.Std.Forms.AddSubShift (writeX64 set_after)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem sys_mem {l : Loc} (h : l ∈ sysReads) : l ∈ ldstReads := List.mem_append_right _ h

theorem gpr_mem (i : Fin 31) : Loc.gpr i ∈ ldstReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩))

theorem bti_mem {l : Loc} (h : l ∈ btiReads) : l ∈ ldstReads := List.mem_append_left _
    (List.mem_append_right _ h)

theorem sysEq_of_agree {r r' : Regs} (h : Agree ldstReads r r') : SysEq r r' where
  feat := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (h _ (sys_mem (by decide : Loc.field .FeatureImpl ∈ sysReads)))
    simpa [Loc.copy] using this
  sp := agree_SP_EL0 h (sys_mem (by decide))
  tstate := by
    have := congrArg (fun q : Regs => q.TSTATE) (h _ (sys_mem (by
        decide : Loc.field .TSTATE ∈ sysReads)))
    simpa [Loc.copy] using this
  inflight := agree_bBool h .SPESampleInFlight (sys_mem (by decide))
  subclass := by
    have := congrArg (fun q : Regs => q.bank_BitVec_8 .SPESampleSubclass)
      (h _ (sys_mem (by decide : Loc.bBitVec_8 .SPESampleSubclass ∈ sysReads)))
    simpa [Loc.copy] using this
  b64 := fun k hk => agree_b64 h k (sys_mem (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)))

theorem accEL_false (r : Regs) : accEL false r = EL0 := rfl


theorem haveEL_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) : haveEL r el = haveEL r' el :=
    by
  unfold haveEL
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide)]
  all_goals rfl

theorem hasEL2_agree {r r' : Regs} (e : SysEq r r')  : hasEL2 r = hasEL2 r' := by
  unfold hasEL2
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e]
  repeat (first
      | rw [haveEL_agree e])
  all_goals rfl

theorem hasEL3_agree {r r' : Regs} (e : SysEq r r')  : hasEL3 r = hasEL3 r' := by
  unfold hasEL3
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e])
  all_goals rfl

theorem nonSecure_agree {r r' : Regs} (e : SysEq r r')  : nonSecure r = nonSecure r' := by
  unfold nonSecure
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e])
  all_goals rfl

theorem secureEL2_agree {r r' : Regs} (e : SysEq r r')  : secureEL2 r = secureEL2 r' := by
  unfold secureEL2
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e])
  all_goals rfl

theorem secureEL2Allowed_agree {r r' : Regs} (e : SysEq r r')  : secureEL2Allowed r =
    secureEL2Allowed r' := by
  unfold secureEL2Allowed
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e])
  all_goals rfl

theorem el2At_agree {r r' : Regs} (e : SysEq r r')  : el2At r = el2At r' := by
  unfold el2At
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e])
  all_goals rfl

theorem el2Sites_agree {r r' : Regs} (e : SysEq r r')  : el2Sites r = el2Sites r' := by
  unfold el2Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e])
  all_goals rfl

theorem hostBits_agree {r r' : Regs} (e : SysEq r r')  : hostBits r = hostBits r' := by
  unfold hostBits
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e])
  all_goals rfl

theorem hostAt_agree {r r' : Regs} (e : SysEq r r')  : hostAt r = hostAt r' := by
  unfold hostAt
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e])
  all_goals rfl

theorem hostSites_agree {r r' : Regs} (e : SysEq r r')  : hostSites r = hostSites r' := by
  unfold hostSites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e])
  all_goals rfl

theorem rmeEL3_agree {r r' : Regs} (e : SysEq r r')  : rmeEL3 r = rmeEL3 r' := by
  unfold rmeEL3
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e])
  all_goals rfl

theorem effectiveSCR_EL3_NS_agree {r r' : Regs} (e : SysEq r r')  : effectiveSCR_EL3_NS r =
    effectiveSCR_EL3_NS r' := by
  unfold effectiveSCR_EL3_NS
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e])
  all_goals rfl

theorem nseNS_agree {r r' : Regs} (e : SysEq r r')  : nseNS r = nseNS r' := by
  unfold nseNS
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e])
  all_goals rfl

theorem security0_agree {r r' : Regs} (e : SysEq r r')  : security0 r = security0 r' := by
  unfold security0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e])
  all_goals rfl

theorem security0Sites_agree {r r' : Regs} (e : SysEq r r')  : security0Sites r = security0Sites r'
    := by
  unfold security0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e])
  all_goals rfl

theorem mpam2_agree {r r' : Regs} (e : SysEq r r')  : mpam2 r = mpam2 r' := by
  unfold mpam2
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e])
  all_goals rfl

theorem mpam3_agree {r r' : Regs} (e : SysEq r r')  : mpam3 r = mpam3 r' := by
  unfold mpam3
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e])
  all_goals rfl

theorem mpam1_agree {r r' : Regs} (e : SysEq r r')  : mpam1 r = mpam1 r' := by
  unfold mpam1
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e])
  all_goals rfl

theorem mpamEnabled_agree {r r' : Regs} (e : SysEq r r')  : mpamEnabled r = mpamEnabled r' := by
  unfold mpamEnabled
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e])
  all_goals rfl

theorem usePrimaryEL2_agree {r r' : Regs} (e : SysEq r r')  : usePrimaryEL2 r = usePrimaryEL2 r' :=
    by
  unfold usePrimaryEL2
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e])
  all_goals rfl

theorem usePrimaryEL10_agree {r r' : Regs} (e : SysEq r r')  : usePrimaryEL10 r = usePrimaryEL10 r'
    := by
  unfold usePrimaryEL10
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e])
  all_goals rfl

theorem usePrimaryEL10Sites_agree {r r' : Regs} (e : SysEq r r')  : usePrimaryEL10Sites r =
    usePrimaryEL10Sites r' := by
  unfold usePrimaryEL10Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e])
  all_goals rfl

theorem altSecure0_agree {r r' : Regs} (e : SysEq r r') (p : PARTIDspaceType) : altSecure0 r p =
    altSecure0 r' p := by
  unfold altSecure0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e])
  all_goals rfl

theorem altSecure0Sites_agree {r r' : Regs} (e : SysEq r r')  : altSecure0Sites r = altSecure0Sites
    r' := by
  unfold altSecure0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e])
  all_goals rfl

theorem altRealm0_agree {r r' : Regs} (e : SysEq r r') (p : PARTIDspaceType) : altRealm0 r p =
    altRealm0 r' p := by
  unfold altRealm0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e])
  all_goals rfl

theorem altRealm0Sites_agree {r r' : Regs} (e : SysEq r r')  : altRealm0Sites r = altRealm0Sites r'
    := by
  unfold altRealm0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e])
  all_goals rfl

theorem altSpace0_agree {r r' : Regs} (e : SysEq r r') (sec : SecurityState) (p : PARTIDspaceType) :
    altSpace0 r sec p = altSpace0 r' sec p := by
  unfold altSpace0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e])
  all_goals rfl

theorem altSpace0Sites_agree {r r' : Regs} (e : SysEq r r') (sec : SecurityState) (p :
    PARTIDspaceType) : altSpace0Sites r sec p = altSpace0Sites r' sec p := by
  unfold altSpace0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e])
  all_goals rfl

theorem mpamidr_agree {r r' : Regs} (e : SysEq r r')  : mpamidr r = mpamidr r' := by
  unfold mpamidr
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e])
  all_goals rfl

theorem mpamhcr_agree {r r' : Regs} (e : SysEq r r')  : mpamhcr r = mpamhcr r' := by
  unfold mpamhcr
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e])
  all_goals rfl

theorem hcr2_agree {r r' : Regs} (e : SysEq r r')  : hcr2 r = hcr2 r' := by
  unfold hcr2
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e])
  all_goals rfl

theorem vpmv_agree {r r' : Regs} (e : SysEq r r')  : vpmv r = vpmv r' := by
  unfold vpmv
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e])
  all_goals rfl

theorem partidOf_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) : partidOf el r = partidOf el
    r' := by
  unfold partidOf
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e])
  all_goals rfl

theorem pmgOf_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) : pmgOf el r = pmgOf el r' := by
  unfold pmgOf
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e])
  all_goals rfl

theorem isVirtual_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) : isVirtual el r = isVirtual
    el r' := by
  unfold isVirtual
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e])
  all_goals rfl

theorem isVirtualSites_agree {r r' : Regs} (e : SysEq r r')  : isVirtualSites r = isVirtualSites r'
    := by
  unfold isVirtualSites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e])
  all_goals rfl

theorem virtOf_agree {r r' : Regs} (e : SysEq r r') (v : BitVec 16) : virtOf r v = virtOf r' v := by
  unfold virtOf
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e])
  all_goals rfl

theorem vpmwOf_agree {r r' : Regs} (e : SysEq r r') (vp : Int) : vpmwOf r vp = vpmwOf r' vp := by
  unfold vpmwOf
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e])
  all_goals rfl

theorem vbit_agree {r r' : Regs} (e : SysEq r r') (v : BitVec 16) : vbit r v = vbit r' v := by
  unfold vbit
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e])
  all_goals rfl

theorem mapV_agree {r r' : Regs} (e : SysEq r r') (v : BitVec 16) : mapV r v = mapV r' v := by
  unfold mapV
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e])
  all_goals rfl

theorem mapVSites_agree {r r' : Regs} (e : SysEq r r') (v : BitVec 16) : mapVSites r v = mapVSites
    r' v := by
  unfold mapVSites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e])
  all_goals rfl

theorem genPartid_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) : genPartid el r = genPartid
    el r' := by
  unfold genPartid
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e])
  all_goals rfl

theorem genPartidSites_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) : genPartidSites el r =
    genPartidSites el r' := by
  unfold genPartidSites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e])
  all_goals rfl

theorem genPmg_agree {r r' : Regs} (e : SysEq r r') (el : BitVec 2) (perr : Bool) : genPmg el perr r
    = genPmg el perr r' := by
  unfold genPmg
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e])
  all_goals rfl

theorem genPmgSites_agree {r r' : Regs} (e : SysEq r r') (perr : Bool) : genPmgSites perr r =
    genPmgSites perr r' := by
  unfold genPmgSites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e])
  all_goals rfl

theorem gstplk_agree {r r' : Regs} (e : SysEq r r')  : gstplk r = gstplk r' := by
  unfold gstplk
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e])
  all_goals rfl

theorem effEL_agree {r r' : Regs} (e : SysEq r r')  : effEL r = effEL r' := by
  unfold effEL
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e])
  all_goals rfl

theorem genMpam0_agree {r r' : Regs} (e : SysEq r r') (p : PARTIDspaceType) : genMpam0 r p =
    genMpam0 r' p := by
  unfold genMpam0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e])
  all_goals rfl

theorem genMpam0Sites_agree {r r' : Regs} (e : SysEq r r')  : genMpam0Sites r = genMpam0Sites r' :=
    by
  unfold genMpam0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e])
  all_goals rfl

theorem p0_agree {r r' : Regs} (e : SysEq r r')  : p0 r = p0 r' := by
  unfold p0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e])
  all_goals rfl

theorem defaultFirst_agree {r r' : Regs} (e : SysEq r r')  : defaultFirst r = defaultFirst r' := by
  unfold defaultFirst
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e])
  all_goals rfl

theorem altOn_agree {r r' : Regs} (e : SysEq r r')  : altOn r = altOn r' := by
  unfold altOn
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e])
  all_goals rfl

theorem p1_agree {r r' : Regs} (e : SysEq r r')  : p1 r = p1 r' := by
  unfold p1
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e])
  all_goals rfl

theorem p1Sites_agree {r r' : Regs} (e : SysEq r r')  : p1Sites r = p1Sites r' := by
  unfold p1Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e])
  all_goals rfl

theorem forceOn_agree {r r' : Regs} (e : SysEq r r')  : forceOn r = forceOn r' := by
  unfold forceOn
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e])
  all_goals rfl

theorem p2_agree {r r' : Regs} (e : SysEq r r')  : p2 r = p2 r' := by
  unfold p2
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e])
  all_goals rfl

theorem sdefltOn_agree {r r' : Regs} (e : SysEq r r')  : sdefltOn r = sdefltOn r' := by
  unfold sdefltOn
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e])
  all_goals rfl

theorem sdeflt_agree {r r' : Regs} (e : SysEq r r')  : sdeflt r = sdeflt r' := by
  unfold sdeflt
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e])
  all_goals rfl

theorem mpamGPR0_agree {r r' : Regs} (e : SysEq r r')  : mpamGPR0 r = mpamGPR0 r' := by
  unfold mpamGPR0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e])
  all_goals rfl

theorem mpamGPR0Sites_agree {r r' : Regs} (e : SysEq r r')  : mpamGPR0Sites r = mpamGPR0Sites r' :=
    by
  unfold mpamGPR0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e])
  all_goals rfl

theorem tmeFlag_agree {r r' : Regs} (e : SysEq r r')  : tmeFlag r = tmeFlag r' := by
  unfold tmeFlag
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e, mpamGPR0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e]
      | rw [mpamGPR0Sites_agree e])
  all_goals rfl

theorem accSites_agree {r r' : Regs} (e : SysEq r r')  : accSites r = accSites r' := by
  unfold accSites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e, mpamGPR0Sites_agree e, tmeFlag_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e]
      | rw [mpamGPR0Sites_agree e]
      | rw [tmeFlag_agree e])
  all_goals rfl

theorem accGPR0_agree {r r' : Regs} (e : SysEq r r') (memop : MemOp) (nt tc : Bool) (D :
    AccessDescriptor) : accGPR0 memop nt false tc D r = accGPR0 memop nt false tc D r' := by
  unfold accGPR0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e, mpamGPR0Sites_agree e, tmeFlag_agree e, accSites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e]
      | rw [mpamGPR0Sites_agree e]
      | rw [tmeFlag_agree e]
      | rw [accSites_agree e])
  all_goals rfl

theorem regime0Sites_agree {r r' : Regs} (e : SysEq r r')  : regime0Sites r = regime0Sites r' := by
  unfold regime0Sites
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e, mpamGPR0Sites_agree e, tmeFlag_agree e, accSites_agree e, accGPR0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e]
      | rw [mpamGPR0Sites_agree e]
      | rw [tmeFlag_agree e]
      | rw [accSites_agree e]
      | rw [accGPR0_agree e])
  all_goals rfl

theorem sctlr0_agree {r r' : Regs} (e : SysEq r r')  : sctlr0 r = sctlr0 r' := by
  unfold sctlr0
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e, mpamGPR0Sites_agree e, tmeFlag_agree e, accSites_agree e, accGPR0_agree e,
        regime0Sites_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e]
      | rw [mpamGPR0Sites_agree e]
      | rw [tmeFlag_agree e]
      | rw [accSites_agree e]
      | rw [accGPR0_agree e]
      | rw [regime0Sites_agree e])
  all_goals rfl

theorem spBad_agree {r r' : Regs} (e : SysEq r r')  : spBad r = spBad r' := by
  unfold spBad
  try simp only [Register.SCR_EL3, Register.HCR_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Register.MPAM0_EL1, Register._MPAM1_EL1, Register.MPAM2_EL2, Register._MPAM3_EL3,
        Register.MPAMIDR_EL1, Register.MPAMHCR_EL2, Register.MPAMVPMV_EL2, Register.MPAMVPM0_EL2,
        Register.MPAMVPM1_EL2, Register.MPAMVPM2_EL2, Register.MPAMVPM3_EL2, Register.MPAMVPM4_EL2,
        Register.MPAMVPM5_EL2, Register.MPAMVPM6_EL2, Register.MPAMVPM7_EL2, Regs.ref_BitVec_64,
        Register.TSTATE_get, accEL_false, featureAt_congr e.feat, e.sp, e.tstate, e.b64 .SCR_EL3 (by
        decide), e.b64 .HCR_EL2 (by decide), e.b64 .SCTLR_EL1 (by decide), e.b64 .SCTLR_EL2 (by
        decide), e.b64 .MPAM0_EL1 (by decide), e.b64 ._MPAM1_EL1 (by decide), e.b64 .MPAM2_EL2 (by
        decide), e.b64 ._MPAM3_EL3 (by decide), e.b64 .MPAMIDR_EL1 (by decide), e.b64 .MPAMHCR_EL2
        (by decide), e.b64 .MPAMVPMV_EL2 (by decide), e.b64 .MPAMVPM0_EL2 (by decide), e.b64
        .MPAMVPM1_EL2 (by decide), e.b64 .MPAMVPM2_EL2 (by decide), e.b64 .MPAMVPM3_EL2 (by decide),
        e.b64 .MPAMVPM4_EL2 (by decide), e.b64 .MPAMVPM5_EL2 (by decide), e.b64 .MPAMVPM6_EL2 (by
        decide), e.b64 .MPAMVPM7_EL2 (by decide), haveEL_agree e, hasEL2_agree e, hasEL3_agree e,
        nonSecure_agree e, secureEL2_agree e, secureEL2Allowed_agree e, el2At_agree e,
        el2Sites_agree e, hostBits_agree e, hostAt_agree e, hostSites_agree e, rmeEL3_agree e,
        effectiveSCR_EL3_NS_agree e, nseNS_agree e, security0_agree e, security0Sites_agree e,
        mpam2_agree e, mpam3_agree e, mpam1_agree e, mpamEnabled_agree e, usePrimaryEL2_agree e,
        usePrimaryEL10_agree e, usePrimaryEL10Sites_agree e, altSecure0_agree e,
        altSecure0Sites_agree e, altRealm0_agree e, altRealm0Sites_agree e, altSpace0_agree e,
        altSpace0Sites_agree e, mpamidr_agree e, mpamhcr_agree e, hcr2_agree e, vpmv_agree e,
        partidOf_agree e, pmgOf_agree e, isVirtual_agree e, isVirtualSites_agree e, virtOf_agree e,
        vpmwOf_agree e, vbit_agree e, mapV_agree e, mapVSites_agree e, genPartid_agree e,
        genPartidSites_agree e, genPmg_agree e, genPmgSites_agree e, gstplk_agree e, effEL_agree e,
        genMpam0_agree e, genMpam0Sites_agree e, p0_agree e, defaultFirst_agree e, altOn_agree e,
        p1_agree e, p1Sites_agree e, forceOn_agree e, p2_agree e, sdefltOn_agree e, sdeflt_agree e,
        mpamGPR0_agree e, mpamGPR0Sites_agree e, tmeFlag_agree e, accSites_agree e, accGPR0_agree e,
        regime0Sites_agree e, sctlr0_agree e]
  repeat (first
      | rw [haveEL_agree e]
      | rw [hasEL2_agree e]
      | rw [hasEL3_agree e]
      | rw [nonSecure_agree e]
      | rw [secureEL2_agree e]
      | rw [secureEL2Allowed_agree e]
      | rw [el2At_agree e]
      | rw [el2Sites_agree e]
      | rw [hostBits_agree e]
      | rw [hostAt_agree e]
      | rw [hostSites_agree e]
      | rw [rmeEL3_agree e]
      | rw [effectiveSCR_EL3_NS_agree e]
      | rw [nseNS_agree e]
      | rw [security0_agree e]
      | rw [security0Sites_agree e]
      | rw [mpam2_agree e]
      | rw [mpam3_agree e]
      | rw [mpam1_agree e]
      | rw [mpamEnabled_agree e]
      | rw [usePrimaryEL2_agree e]
      | rw [usePrimaryEL10_agree e]
      | rw [usePrimaryEL10Sites_agree e]
      | rw [altSecure0_agree e]
      | rw [altSecure0Sites_agree e]
      | rw [altRealm0_agree e]
      | rw [altRealm0Sites_agree e]
      | rw [altSpace0_agree e]
      | rw [altSpace0Sites_agree e]
      | rw [mpamidr_agree e]
      | rw [mpamhcr_agree e]
      | rw [hcr2_agree e]
      | rw [vpmv_agree e]
      | rw [partidOf_agree e]
      | rw [pmgOf_agree e]
      | rw [isVirtual_agree e]
      | rw [isVirtualSites_agree e]
      | rw [virtOf_agree e]
      | rw [vpmwOf_agree e]
      | rw [vbit_agree e]
      | rw [mapV_agree e]
      | rw [mapVSites_agree e]
      | rw [genPartid_agree e]
      | rw [genPartidSites_agree e]
      | rw [genPmg_agree e]
      | rw [genPmgSites_agree e]
      | rw [gstplk_agree e]
      | rw [effEL_agree e]
      | rw [genMpam0_agree e]
      | rw [genMpam0Sites_agree e]
      | rw [p0_agree e]
      | rw [defaultFirst_agree e]
      | rw [altOn_agree e]
      | rw [p1_agree e]
      | rw [p1Sites_agree e]
      | rw [forceOn_agree e]
      | rw [p2_agree e]
      | rw [sdefltOn_agree e]
      | rw [sdeflt_agree e]
      | rw [mpamGPR0_agree e]
      | rw [mpamGPR0Sites_agree e]
      | rw [tmeFlag_agree e]
      | rw [accSites_agree e]
      | rw [accGPR0_agree e]
      | rw [regime0Sites_agree e]
      | rw [sctlr0_agree e])
  all_goals rfl


/-! ## The programs read `ldstReads` -/

theorem toReadsList {r r' : Regs} (h : Agree ldstReads r r') :
    Agree IsaWitness.Std.Forms.AddSubShift.readsList r r' :=
  fun l hl => h l (List.mem_append_left _ hl)

theorem accGPRProg_reads (memop : MemOp) (nt tc : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ D, (k D).Reads ldstReads) : (accGPRProg memop nt false tc k).Reads ldstReads :=
  .choose fun D => .skip (fun _ _ h => accSites_agree (sysEq_of_agree h))
    (.peek (fun _ _ h => accGPR0_agree (sysEq_of_agree h) memop nt tc D) hk)

theorem spCheckProg_reads {k : Prog} (hk : k.Reads ldstReads) : (spCheckProg k).Reads ldstReads :=
  .bump <| .skip (fun _ _ h => by rw [regime0Sites_agree (sysEq_of_agree h)])
    (.test (fun _ _ h => spBad_agree (sysEq_of_agree h)) (.call (fun _ _ _ => rfl) (fun _ => hk))
        hk)

theorem baseProg_reads (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, (k v).Reads ldstReads) :
    (baseProg Rn k).Reads ldstReads := by
  unfold baseProg
  split
  · exact spCheckProg_reads (.peek (fun _ _ h => (sysEq_of_agree h).sp) hk)
  · exact .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rn (toReadsList h)) hk

theorem setX_reads (d : BitVec 5) (v : BitVec 64) {k : Prog} (hk : k.Reads ldstReads) :
    (setX d v k).Reads ldstReads := by
  refine .setRegs (fun _ _ r r' _ _ => ?_) hk
  intro l hl
  unfold xFp at hl
  split at hl
  · rename_i hrange
    have hne : d.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl
    subst l
    simp [writeX64, hne, Loc.copy, set_after, Vector.getElem_setIfInBounds]
  · simp at hl

theorem speTail_reads : speTail.Reads ldstReads := by
  refine .test (fun s s' h => (sysEq_of_agree h).inflight) (.setRegs (fun _ _ r r' _ h => ?_) .done)
      .done
  have hs := (sysEq_of_agree h).subclass
  intro l hl
  simp only [speFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp [Loc.copy, speGPR, Register.SPESampleClass, Register.SPESampleSubclass,
        Register.SPESampleSubclassValid,
      Regs.ref_BitVec_2, Regs.ref_BitVec_8, Regs.ref_Bool, hs, regmap_set_self]

theorem loadUProg_reads (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    :
    (loadUProg dsz regsize signed Rn Rt offset).Reads ldstReads :=
  .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    .call (fun _ _ _ => rfl) fun _ => setX_reads _ _ speTail_reads

theorem storeData_agree (dsz : Nat) (Rt : BitVec 5) {r r' : Regs} (h : Agree ldstReads r r') :
    storeData dsz Rt r = storeData dsz Rt r' := by
  simp only [storeData, IsaWitness.Std.Forms.AddSubShift.gpr_agree (toReadsList h)]

theorem storeUProg_reads (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    (storeUProg dsz Rn Rt offset).Reads ldstReads :=
  .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    .peek (fun _ _ h => storeData_agree dsz Rt h) fun _ =>
        .call (fun _ _ _ => rfl) fun _ => speTail_reads

theorem ldstReads_bti : ∀ l ∈ btiReads, l ∈ ldstReads := fun _ hl => bti_mem hl

end
end IsaWitness.Std.LdstKit
