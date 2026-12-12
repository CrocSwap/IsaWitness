module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgW
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgWDefs
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal
public import IsaWitness.Std.Cycle.Proof.S3GapWriteV2
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedV2
public import IsaWitness.Std.Cycle.Proof.DcVa.ZvaLeaf
import all IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinal
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgWDefs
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

/-! # D363: the land chain with the configuration at the actual start, on the V2 write gap

`s3_partTaken_final_scoped357CfgW`: `s3_partTaken_final_scoped357` through `s3_partTaken_of_gaps2_scopedCfgW` at the
structural scope `LandScopeQ357S`, census condition `CensusEncQV2`, Gap 11R closed by `sysRegDispatchClosedPt357_proved`.
Inputs: the census (`census_enc_v2`, modsys), draw safety (`drawsSafe_s3_free`, modsys) and `DcLeavesResV2`
(`dcLeavesResV2_proved`, surge-stageb); the DC ZVA leaf comes from `DcVa.zva_sysLeafOK` as in `s3_partTaken_final_scoped_v2`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The structural scope with the configuration gives the old land scope. -/
theorem landScopeQ357_of_S {α : Type} {u : IsaWitness.Std.State} {c : Call α} (hcfg : CfgScope u)
    (h : LandScopeQ357S u c) : LandScopeQ357 u c := by
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  have h0 := h.1.2
  cases c with
  | sys op => exact ⟨h0, hcfg⟩
  | _ => trivial

/-- `writePO_absurd` at the V2 write condition (the `writePO` clause is unchanged). -/
theorem writePO_absurdV2 {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {hi : Bool} {v : BitVec (n * 8)}
    (hQ : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.writePO va n acc pair hi v))) : False := by
  unfold WithWriteV2 at hQ
  exact writePO_absurd hQ

/-- **The land chain, D363 + B3 (conditional on census, draw safety, `DcLeavesResV2`).** -/
theorem s3_partTaken_final_scoped357CfgW
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → PartTakenInventoryCensus2 @CensusEncQV2 inv)
    (drawsSafe : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)
      (acc : AccessDescriptor), S3Hyp inv s c acc → ∀ (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    (dcRes : DcLeavesResV2) :
    PartTakenScopedByCfg @LandScopeQ357S :=
    s3_partTaken_of_gaps2_scopedCfgW (Q := @CensusEncQV2) (S := @LandScopeQ357S)
        (P := fun u c => WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c ∧ LandScopeQImp u c ∧ PmxevReadQ c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c hcfg h1 h2 => ⟨h1.1 (noDefect_of_callScope u c h2.1.1), landScopeQImp_of u c (landScopeQ357_of_S hcfg h2).1 h1.2, h2.2⟩)
        (seeRetryInv := fun H hcl hc0 hctx hrun hsee hEI =>
          S3SeeRetryFinal.seeRetryInv_of_link H.invCanon (drawsSafe _ _ _ _ H) hcl hc0 hctx hrun hsee hEI)
        (excArgs := fun e hI h => excArgs_gap e hI h.1)
        (el3Traps := fun e hC hW hWd ha64 hI h => el3Traps_of_gapFp e hC.foot hW hWd ha64 hI h)
        (memReadArgs := fun hC hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc hQ => memReadPremise_of_readQ_any hB hM hI (readQ_of (va := va) (n := n) (acc := acc) hQ.1),
            fun va n acc pair hQ => memReadPPremise_of_readPQ_any hB hM hI (readPQ_of (va := va) (n := n) (acc := acc) (pair := pair) hQ.1)⟩)
        (memStoreArgs := fun hC hW ha64 hB hI => by
          obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
          have hM := memPremises_reachExec H hReach H.memCfg
          exact ⟨fun va n acc v hQ => memWrite_runOK2_of_writeV2 (va := va) (n := n) (acc := acc) (v := v) hW ha64 hB hM hI hQ.1,
            fun va n acc pair v hQ => memWritePPremise_of_writePQ_any hW ha64 hB hM hI v (writePQ_of (va := va) (n := n) (acc := acc) (pair := pair) (v := v) hI hQ.1),
            fun _ _ _ _ _ _ hQ => (writePO_absurdV2 hQ.1).elim⟩)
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
            (DcVa.dcByVa_sysLeafOK hW ha64 (dcRes hC).1) (DcVa.zva_sysLeafOK hC hW ha64 (dcRes hC).2.1 (dcRes hC).2.2))
        (sysCallsT := fun f o hC hI h => sysCallsT_of_writePState writePStateRes_proved f o hC hI h.1)
        (sysRegCallsT := sysRegCallsT357_of_closedPt sysRegDispatchClosedPt357_proved)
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
