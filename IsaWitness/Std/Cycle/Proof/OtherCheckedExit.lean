/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CheckedTable
public import IsaWitness.Std.Cycle.Proof.BranchOrder
public import IsaWitness.Std.Cycle.Proof.CensusFaultForm
public import IsaWitness.Std.Cycle.Proof.ProfileFaultForm
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.ExclPairExit
public import IsaWitness.Std.Cycle.Proof.ExactFormExit
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table

/-! # OtherCheckedExit: `FormExitFP` for every form outside the system and structure load residuals

Dispatch on `checkedTable_cover`: each checked family gives its own exit (census, profile, static fault,
integer, access, exclusive pair), the 19 branch forms (`formsBranch`, which includes `BTI` and `GCSB`) use
`BranchFaultForm.exit`, and `FSQRT` is excluded because it has no inventory entry. What remains is
`residualOther` (41 system forms) and `residualStructureLoads` (20). -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The system residual: `residualSystem` without `BTI` and `GCSB`, which `formsBranch` covers. -/
@[expose] def residualOther : List Form :=
  [.«autia_aarch64_instrs_integer_pac_autia_hint»,
   .«autib_aarch64_instrs_integer_pac_autib_hint»,
   .«brk_aarch64_instrs_system_exceptions_debug_breakpoint»,
   .«chkfeat_aarch64_instrs_system_hints»,
   .«clrbhb_aarch64_instrs_system_hints»,
   .«csdb_aarch64_instrs_system_hints»,
   .«dgh_aarch64_instrs_system_hints»,
   .«esb_aarch64_instrs_system_hints»,
   .«hint_aarch64_instrs_system_hints»,
   .«nop_aarch64_instrs_system_hints»,
   .«psb_aarch64_instrs_system_hints»,
   .«sev_aarch64_instrs_system_hints»,
   .«sevl_aarch64_instrs_system_hints»,
   .«tsb_aarch64_instrs_system_hints»,
   .«wfe_aarch64_instrs_system_hints»,
   .«wfi_aarch64_instrs_system_hints»,
   .«yield_aarch64_instrs_system_hints»,
   .«dcps1_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps2_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps3_aarch64_instrs_system_exceptions_debug_exception»,
   .«dmb_aarch64_instrs_system_barriers_dmb»,
   .«dsb_aarch64_instrs_system_barriers_dsb»,
   .«dsb_aarch64_instrs_system_barriers_dsb_nxs»,
   .«hlt_aarch64_instrs_system_exceptions_debug_halt»,
   .«hvc_aarch64_instrs_system_exceptions_runtime_hvc»,
   .«isb_aarch64_instrs_system_barriers_isb»,
   .«mrs_aarch64_instrs_system_register_system»,
   .«msr_reg_aarch64_instrs_system_register_system»,
   .«msr_imm_aarch64_instrs_system_register_cpsr»,
   .«pacia_aarch64_instrs_integer_pac_pacia_hint»,
   .«pacib_aarch64_instrs_integer_pac_pacib_hint»,
   .«sb_aarch64_instrs_system_barriers_sb»,
   .«smc_aarch64_instrs_system_exceptions_runtime_smc»,
   .«svc_aarch64_instrs_system_exceptions_runtime_svc»,
   .«sys_aarch64_instrs_system_sysops»,
   .«sysl_aarch64_instrs_system_sysops»,
   .«sysp_aarch64_instrs_system_sysops_128»,
   .«udf_perm_undef_aarch64_instrs_udf»,
   .«wfet_aarch64_instrs_system_sysinstwithreg_wfet»,
   .«wfit_aarch64_instrs_system_sysinstwithreg_wfit»,
   .«xpac_aarch64_instrs_integer_pac_strip_hint»]

theorem residualOther_length : residualOther.length = 41 := by decide +kernel

theorem residual_split : ∀ f ∈ residualForms, f ∈ residualOther ∨ f ∈ residualStructureLoads ∨ f ∈ formsBranch := by
  decide +kernel

theorem unsupported_none : ∀ f ∈ Forms.unsupported, fullInventory f = none := by
  decide +kernel

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

-- CORE: the inventory witness is the canonical one, so each checked list applies to `d.witness`.
theorem otherCheckedExit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (hsys : d.form ∉ residualOther) (hst : d.form ∉ residualStructureLoads) :
    FormExitFP (cs.prog real d.fields) sX r := by
  have canon : fullInventory d.form = some d.witness := H.invCanon _ _ d.inInv
  rcases checkedTable_cover d.form with hu | hr | hn
  · simp only [checkedUnion, List.mem_append, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h
    · exact CensusFaultForm.exit H reach form args (checkedCensusFamilies _ h _ canon)
    · exact ProfileFaultForm.exit H reach form args (checkedProfileFamilies _ h _ canon)
    · exact (exactFormExit_of_case H.toS3HypBase reach form args
        (.inr ((checkedFaultFamilies _ h _ canon).at_case H reach form))).fp
    · exact (exactFormExit_of_checked H reach form args (List.mem_append_left _ h)).fp
    · exact AccessForm.at_case H reach form args (checkedFpFamilies _ h _ canon)
    · exact AccessForm.at_case H reach form args (checkedSaturating0 _ h _ canon)
    · exact AccessForm.at_case H reach form args (checkedSaturating1 _ h _ canon)
    · exact AccessForm.at_case H reach form args (checkedSaturating2 _ h _ canon)
    · exact AccessForm.at_case H reach form args (checkedSaturating3 _ h _ canon)
    · exact exclPairExit H reach form args h
  · rcases residual_split _ hr with h | h | h
    · exact absurd h hsys
    · exact absurd h hst
    · exact BranchFaultForm.exit H reach form args (checkedBranch _ h _ canon)
  · rw [unsupported_none _ hn] at canon
    exact absurd canon (by simp)

end
end IsaWitness.Std.Cycle.Proof
