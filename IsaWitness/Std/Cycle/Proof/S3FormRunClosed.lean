module
public import IsaWitness.Std.Cycle.Proof.S3CensusEncFinalV2
public import IsaWitness.Std.Cycle.Proof.S3DcClosed
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal
public import IsaWitness.Std.Cycle.Proof.S3GapWriteV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinal
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3W11EncQ
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus

public import IsaWitness.Std.Cycle.Proof.S3FormRunEndsCfg

/-! Bind the run theorem to the same guarded census and system-register scope as D363. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The structural scope with the configuration gives the old land scope. -/
private theorem formRunScope357 {α : Type} {u : IsaWitness.Std.State} {c : Call α} (hcfg : CfgScope u)
    (h : LandScopeQ357S u c) : LandScopeQ357 u c := by
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  have h0 := h.1.2
  cases c with
  | sys op => exact ⟨h0, hcfg⟩
  | _ => trivial

/-- Every in-scope executing form, including a witnessed retry, has the run
outcome needed by the whole-cycle assembly. -/
theorem formRun_scoped_closed :
    FormRunScopedByCfg @LandScopeQ357S :=
    formRun_of_gaps_scopedCfgW (Q := fun {α : Type} (u : State) (c : Call α) => (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c) (S := @LandScopeQ357S)
        (P := fun u c => WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c ∧ LandScopeQImp u c ∧ PmxevReadQ c)
        (census := S3PartTakenCensusV2.census_enc_v2) (drawsSafe := S3PartTakenCensusV2.drawsSafe_s3_free) (hP := fun u c hcfg h1 h2 => ⟨h1.1 (noDefect_of_callScope u c h2.1.1), landScopeQImp_of u c (formRunScope357 hcfg h2).1 h1.2, h2.2⟩)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link H.invCanon (S3PartTakenCensusV2.drawsSafe_s3_free _ _ _ _ H) hcl hc0 hctx hrun hsee hEI)
        (excArgs := fun e hI h => excArgs_gap e hI h.1)
        (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc hQ => memReadPremise_of_readQ_any hB hM hI (readQ_of (va := va) (n := n) (acc := acc) hQ.1),
            fun va n acc pair hQ => memReadPPremise_of_readPQ_any hB hM hI (readPQ_of (va := va) (n := n) (acc := acc) (pair := pair) hQ.1)⟩)
        (memStoreArgs := fun {W sX u} hC hW ha64 hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc v hQ => memWrite_runOK2_of_writeV2 (va := va) (n := n) (acc := acc) (v := v) hW ha64 hB hM hI hQ.1,
            fun va n acc pair v hQ => memWritePPremise_of_writePQ_any hW ha64 hB hM hI v (writePQ_of (va := va) (n := n) (acc := acc) (pair := pair) (v := v) hI hQ.1),
            fun _ _ _ _ _ _ hQ => False.elim hQ.1⟩)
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
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcLeavesResV2_proved hC).1) (DcVa.zva_sysLeafOK hC hW ha64 (dcLeavesResV2_proved hC).2.1 (dcLeavesResV2_proved hC).2.2))
        (sysCallsT := fun f o hC hI h => sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegCallsT357_of_closedPt sysRegDispatchClosedPt357_proved)
        (userSysOtherCalls := fun op hC hne hnt hW _ ha64 _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (DcVa.zva_sysLeafOK hC hW ha64 (dcLeavesResV2_proved hC).2.1 (dcLeavesResV2_proved hC).2.2))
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

theorem partFormEnd_scoped_closed : PartFormEndScopedCfg @LandScopeQ357S :=
  partFormEnd_of_runCfg formRun_scoped_closed

theorem partRetire_scoped_closed : PartRetireScopedCfg @LandScopeQ357S :=
  partRetire_of_runCfg formRun_scoped_closed

end

end IsaWitness.Std.Cycle.Proof
