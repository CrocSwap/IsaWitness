/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
public import IsaWitness.Std.Cycle.Proof.S3PorCfgDefs
public import IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinal
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinal
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
public import IsaWitness.Std.Cycle.Proof.S3GapOpenKinds
public import IsaWitness.Std.Cycle.Proof.S3GapDebug
public import IsaWitness.Std.Cycle.Proof.S3GapExclusive
public import IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
public import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
public import IsaWitness.Std.Cycle.Proof.S3FailDsbGap
public import IsaWitness.Std.Cycle.Proof.S3GapAtomicArgs
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
public import IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
public import IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
public import IsaWitness.Std.Cycle.Proof.S3SysCalls
public import IsaWitness.Std.Cycle.Proof.DcVa.Leaves
public import IsaWitness.Std.Cycle.Proof.S3UserSysCallsT
public import IsaWitness.Std.Cycle.Proof.S3OtherCalls
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3W11EncQ
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3W11EncQ
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGenNI
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.OpenAssembly
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadAssembly
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen
public import IsaWitness.Std.Cycle.Proof.S3SysRegCtxGap
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.UnallocNoImpDef
public import IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundReads
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc

/-! D357. Carry the per-program PMXEVCNTR_EL0 read restriction from the call to dispatch.
The write cases and the decoded-field census are unchanged. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

def SysRegDispatchOK357 (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
    NotPmxevCntrEnc op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)) ∧
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
    NotPmuTempxtEnc op0 op1 crn crm op2 →
    NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))


@[expose] def PmxevReadScope : SysOp → Prop
  | .read op0 op1 crn crm op2 _ => NotPmxevCntrEnc op0 op1 crn crm op2
  | _ => True

@[expose] def PmxevReadQ : ∀ {α : Type}, Call α → Prop
  | _, .sys op => PmxevReadScope op
  | _, _ => True

@[expose] def LandScopeQ357 {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  LandScopeQS u c ∧ PmxevReadQ c

theorem pmxevRead_rejected : ¬ PmxevReadScope (.read 3 3 9 13 2 0) := pmxevCntr_negctl

theorem pmxevType_admitted : PmxevReadScope (.read 3 3 9 13 1 0) := pmxevType_inScope

theorem sysRegCallsT_gap357 {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp)
    (hT : PartTakenTerm (Call.sys op)) (hne : ∀ f o, op ≠ .writePState f o)
    (hI : ExecInvW W sX u) (hDisp : SysRegDispatchOK357 W sX) (ht : SysRegTScope op) (hs : SysRWScopeV2 op) (hp : PmxevReadScope op) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) := by
  cases op with
  | read op0 op1 crn crm op2 t =>
      exact runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h) (hDisp.1 op0 op1 crn crm op2 t ht hs.1 hs.2 hp u hI)
  | write op0 op1 crn crm op2 t =>
      exact runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h)
        (hDisp.2 op0 op1 crn crm op2 t ht hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 u hI)
  | writePState f o => exact absurd rfl (hne f o)
  | _ => exact absurd hT (by unfold PartTakenTerm; exact id)

abbrev SysRegCallsT357 : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtx W sX → PartTakenTerm (Call.sys op) →
    (∀ f o, op ≠ .writePState f o) →
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
    UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u →
    (PartTakenQ u (.sys op) ∧ LandScopeQImp u (.sys op) ∧ PmxevReadQ (.sys op)) →
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u)

abbrev SysRegDispatchClosedPt357 : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX → WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → SysGen.SpmOffAt W sX → PmuSwOffAt W sX →
    featureAt sX.regs .FEAT_S1PIE = false → featureAt sX.regs .FEAT_S1POE = false → tdccAtom.holds sX.regs = true →
    SysRegDispatchOK357 W sX

/-- The pointwise closed fact gives Gap 11R at the widened scope: the configuration comes from the call's scope. -/
theorem sysRegCallsT357_of_closedPt (closed : SysRegDispatchClosedPt357) : SysRegCallsT357 :=
  fun op hC hT hne hW hD ha64 _ _ _ hI hQ => by
    have hx : SysRWImpScope op ∧ CfgScope _ := hQ.2.1.2
    obtain ⟨hsc, hspm, hpmu, hpie, hpoe, htdcc⟩ := hx
    exact sysRegCallsT_gap357 op hT hne hI
      (closed hC hW hD ha64 (spmOffAt_of_call hC hI hspm) (pmuSwOffAt_of_call hC hI hpmu)
        ((execInvW_featureAt_eq hI _).symm.trans hpie) ((execInvW_featureAt_eq hI _).symm.trans hpoe)
        (mdscrAtom_atSX hC hI htdcc))
      (sysRegTScope_of_partTakenQ op hQ.1) hsc hQ.2.2

theorem s3_partTaken_final_scoped357 :
    type_of% (fun census drawsSafe (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (dcRes : DcLeavesRes) (sysRegT : SysRegCallsT357) =>
      s3_partTaken_of_gaps2_scoped (Q := @CensusEncQ) (S := @LandScopeQ357) (P := fun u c => PartTakenQ u c ∧ LandScopeQImp u c ∧ PmxevReadQ c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1.1 (noDefect_of_callScope u c h2.1.1), landScopeQImp_of u c h2.1 h1.2, h2.2⟩)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link hMNS hHeavy H.invCanon (drawsSafe _ _ _ _ H) hcl hc0 hctx hrun hsee hEI)
        (excArgs := fun e hI h => excArgs_gap e hI h.1)
        (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc hQ => memReadPremise_of_readQ_any hB hM hI (readQ_of hQ.1),
            fun va n acc pair hQ => memReadPPremise_of_readPQ_any hB hM hI (readPQ_of hQ.1)⟩)
        (memStoreArgs := fun hC hW ha64 hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc v hQ => memWritePremise_of_writeQ_any hW ha64 hB hM hI v (writeQ_of hI hQ.1),
            fun va n acc pair v hQ => memWritePPremise_of_writePQ_any hW ha64 hB hM hI v (writePQ_of hI hQ.1),
            fun _ _ _ _ _ _ hQ => (writePO_absurd hQ.1).elim⟩)
        (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ.1)
        (memExclusiveArgs := fun va size _ hWd hB hM hI =>
          ⟨fun hW h => (memExclusiveArgs_gap va size hWd hB hM hI).1 hW h.1,
           fun h => (memExclusiveArgs_gap va size hWd hB hM hI).2 h.1⟩)
        (memGcsGuard := fun hI => ⟨fun v h => (memGcsGuard_gap hI).1 v h.1, fun v k h => (memGcsGuard_gap hI).2 v k h.1⟩)
        (memOpenKinds := fun _ hW hWd ha64 hB hI =>
          let r := memOpenKinds_gap hW hWd ha64 hB hI
          ⟨fun va cmp op acc h => r.1 va cmp op acc h.1, fun va acc h => r.2.1 va acc h.1,
           fun va acc tag h => r.2.2.1 va acc tag h.1, fun va acc hf h => r.2.2.2.1 va acc hf h.1,
           fun va v acc hf h => r.2.2.2.2.1 va v acc hf h.1, fun va v acc hf h => r.2.2.2.2.2 va v acc hf h.1⟩)
        (sysCalls := fun op hC hNT hW hWd ha64 hI hQ =>
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.1.1.2
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcRes hC).1) (dcRes hC).2)
        (sysCallsT := fun f o hC hI h => sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegT)
        (userSysOtherCalls := fun op hC hne hnt _ _ _ _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (dcRes hC).2)
        (userSysCallsT := fun op hC hTerm hW hWd ha64 hB hCfg hT hI hEsb hQ => by
          by_cases hE : op = .hint .SystemHintOp_ESB
          · subst hE; obtain ⟨hA, hV, hInt⟩ := hEsb rfl; exact hintEsbCall_runOK2 hI hCfg hA hV hInt
          · exact userSysCallsT_gap op hC hTerm hW hWd ha64 hB hCfg hT hI hQ.1
              (fun f o hQ' => sysCallsT_of_writePState writePStateRes_proved f o hC hI hQ') (fun h => absurd h hE))
        (debugCalls := fun op _ hW hWd ha64 hI h => debugCalls_gap op hW hWd ha64 hI h.1)
        (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ.1)
        (otherCalls := fun hC hW hWd ha64 hI hT =>
          let r := otherCalls_gap hC hW hWd ha64 hI hT
          ⟨fun op h => r.1 op h.1, fun op h => r.2.1 op h.1, fun q h => r.2.2.1 q h.1, fun d h => r.2.2.2 d h.1⟩)) :=
  fun census drawsSafe hMNS hHeavy dcRes sysRegT =>
    s3_partTaken_of_gaps2_scoped (Q := @CensusEncQ) (S := @LandScopeQ357) (P := fun u c => PartTakenQ u c ∧ LandScopeQImp u c ∧ PmxevReadQ c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1.1 (noDefect_of_callScope u c h2.1.1), landScopeQImp_of u c h2.1 h1.2, h2.2⟩)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link hMNS hHeavy H.invCanon (drawsSafe _ _ _ _ H) hcl hc0 hctx hrun hsee hEI)
        (excArgs := fun e hI h => excArgs_gap e hI h.1)
        (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc hQ => memReadPremise_of_readQ_any hB hM hI (readQ_of hQ.1),
            fun va n acc pair hQ => memReadPPremise_of_readPQ_any hB hM hI (readPQ_of hQ.1)⟩)
        (memStoreArgs := fun hC hW ha64 hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc v hQ => memWritePremise_of_writeQ_any hW ha64 hB hM hI v (writeQ_of hI hQ.1),
            fun va n acc pair v hQ => memWritePPremise_of_writePQ_any hW ha64 hB hM hI v (writePQ_of hI hQ.1),
            fun _ _ _ _ _ _ hQ => (writePO_absurd hQ.1).elim⟩)
        (memAtomicArgs := fun va cmp op acc hC hB hI hQ => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          exact memAtomicArgs_of_gapCtx va cmp op acc H hReach H.noMteStoreOnly hB hI hQ.1)
        (memExclusiveArgs := fun va size _ hWd hB hM hI =>
          ⟨fun hW h => (memExclusiveArgs_gap va size hWd hB hM hI).1 hW h.1,
           fun h => (memExclusiveArgs_gap va size hWd hB hM hI).2 h.1⟩)
        (memGcsGuard := fun hI => ⟨fun v h => (memGcsGuard_gap hI).1 v h.1, fun v k h => (memGcsGuard_gap hI).2 v k h.1⟩)
        (memOpenKinds := fun _ hW hWd ha64 hB hI =>
          let r := memOpenKinds_gap hW hWd ha64 hB hI
          ⟨fun va cmp op acc h => r.1 va cmp op acc h.1, fun va acc h => r.2.1 va acc h.1,
           fun va acc tag h => r.2.2.1 va acc tag h.1, fun va acc hf h => r.2.2.2.1 va acc hf h.1,
           fun va v acc hf h => r.2.2.2.2.1 va v acc hf h.1, fun va v acc hf h => r.2.2.2.2.2 va v acc hf h.1⟩)
        (sysCalls := fun op hC hNT hW hWd ha64 hI hQ =>
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.1.1.2
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcRes hC).1) (dcRes hC).2)
        (sysCallsT := fun f o hC hI h => sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegT)
        (userSysOtherCalls := fun op hC hne hnt _ _ _ _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (dcRes hC).2)
        (userSysCallsT := fun op hC hTerm hW hWd ha64 hB hCfg hT hI hEsb hQ => by
          by_cases hE : op = .hint .SystemHintOp_ESB
          · subst hE; obtain ⟨hA, hV, hInt⟩ := hEsb rfl; exact hintEsbCall_runOK2 hI hCfg hA hV hInt
          · exact userSysCallsT_gap op hC hTerm hW hWd ha64 hB hCfg hT hI hQ.1
              (fun f o hQ' => sysCallsT_of_writePState writePStateRes_proved f o hC hI hQ') (fun h => absurd h hE))
        (debugCalls := fun op _ hW hWd ha64 hI h => debugCalls_gap op hW hWd ha64 hI h.1)
        (failDsbTransaction := fun hC hI hQ => failDsbTransaction_gap hC hI hQ.1)
        (otherCalls := fun hC hW hWd ha64 hI hT =>
          let r := otherCalls_gap hC hW hWd ha64 hI hT
          ⟨fun op h => r.1 op h.1, fun op h => r.2.1 op h.1, fun q h => r.2.2.1 q h.1, fun d h => r.2.2.2 d h.1⟩)


theorem s3_partTaken_bound_of_closed357 :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (closed : SysRegDispatchClosedPt357) =>
      s3_partTaken_final_scoped357 (census_enc (S3PartTakenCensus.census_s3 hHeavy hSlow) encCensus_proved)
        (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy dcRes (sysRegCallsT357_of_closedPt closed)) :=
  fun hMNS hHeavy hSlow dcRes closed =>
    s3_partTaken_final_scoped357 (census_enc (S3PartTakenCensus.census_s3 hHeavy hSlow) encCensus_proved)
      (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy dcRes (sysRegCallsT357_of_closedPt closed)

end

end IsaWitness.Std.Cycle.Proof
