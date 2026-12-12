/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.DcVa.ZvaLeaf

/-! # `s3_partTaken_final_scoped_v2` (decision 264)

The scoped S3 part-taken theorem with Gap 11's residual versioned: `DcLeavesResV2` names the DC / IC translation
contract (decisions 170, 194), the DCZero translation contract and the DC ZVA store frame (decision 264). The DC ZVA
leaf is proved from them (`DcVa.zva_sysLeafOK`), for both the `SYS` DC ZVA call and `Call.userSys (.dcZva _)`
(decision 245). `s3_partTaken_final_scoped` (V1, residual `DcLeavesRes`) is kept. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Gap 11 residuals, V2 (decisions 123, 194, 195, 264): the DC / IC translation contract, the DCZero translation
contract and the DC ZVA store frame. The 14 by-VA leaves and the DC ZVA leaf are proved under them. -/
abbrev DcLeavesResV2 : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX →
    DcVa.DcTranslateContract W sX ∧ DcVa.DcZeroTranslateContract W sX ∧ DcVa.ZvaStoreFrame W sX

/-- **S3 part-taken at `PartTakenQ`, scoped, V2 (decisions 159.3, 160, 264)**: `s3_partTaken_final_scoped` with the
Gap 11 residual `DcLeavesResV2` in place of `DcLeavesRes`: the DC ZVA leaf is proved (`DcVa.zva_sysLeafOK`) under the
DCZero translation contract and the DC ZVA store frame. The rest is unchanged: `s3_partTaken_final` without the false
per-call memory residual of decisions 111/121; its conclusion is `PartTakenScopedBy LandScopeQ`, a call scope only
(bit-55-straddling data accesses and ordered pair loads outside the AdvSIMD halves are in scope, plan items 3.6 and 3.7). -/
theorem s3_partTaken_final_scoped_v2 :
    type_of% (fun census drawsSafe (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (dcRes : DcLeavesResV2) (dispRes : SysRegDispatchRes) =>
      s3_partTaken_of_gaps2_scoped (Q := @CensusQ) (S := @LandScopeQ) (P := fun u c => PartTakenQ u c ∧ LandScopeQ u c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1 (noDefect_of_callScope u c h2), h2⟩)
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
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.2
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcRes hC).1) (DcVa.zva_sysLeafOK hC hW ha64 (dcRes hC).2.1 (dcRes hC).2.2))
        (sysCallsT := fun f o hC hI h => sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegCallsT_of_dispatchQS (S := @LandScopeQ) dispRes)
        (userSysOtherCalls := fun op hC hne hnt hW _ ha64 _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (DcVa.zva_sysLeafOK hC hW ha64 (dcRes hC).2.1 (dcRes hC).2.2))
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
  fun census drawsSafe hMNS hHeavy dcRes dispRes =>
    s3_partTaken_of_gaps2_scoped (Q := @CensusQ) (S := @LandScopeQ) (P := fun u c => PartTakenQ u c ∧ LandScopeQ u c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1 (noDefect_of_callScope u c h2), h2⟩)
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
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.2
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcRes hC).1) (DcVa.zva_sysLeafOK hC hW ha64 (dcRes hC).2.1 (dcRes hC).2.2))
        (sysCallsT := fun f o hC hI h => sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegCallsT_of_dispatchQS (S := @LandScopeQ) dispRes)
        (userSysOtherCalls := fun op hC hne hnt hW _ ha64 _ _ hI _ =>
          userSysOtherCalls_gap op hne hnt hI (DcVa.zva_sysLeafOK hC hW ha64 (dcRes hC).2.1 (dcRes hC).2.2))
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

end

end IsaWitness.Std.Cycle.Proof
