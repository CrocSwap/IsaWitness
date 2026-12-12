module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3W11EncQ
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
public import IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Std.Cycle.Proof.S3PorCfgDefs
public import IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
public import IsaWitness.Std.Cycle.Proof.S3W11EncQ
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
public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS

/-!
# DISPRES W11 (decision 338): the decoded field ranges from the census

`EncRange` (`S3SysRegDispatchV2`) moves from the run scope to the census: `CensusEncQ := CensusQ ∧ EncQ`, where `EncQ`
asks `EncRange` at every `MRS` / `MSR` call. The census side `EncCensus` (ct-1: `CallArgs EncQ` for every inventory
form; the forms pass `UInt` of bit slices) is combined with `census_s3` by `census_enc`. The land scope `LandScopeQS` is
`LandScopeQImp` without `EncRange`; `landScopeQImp_of` rebuilds `LandScopeQImp` from it and `EncQ`, so every gap is
unchanged. New file only.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `SysRWScopeV2` without `EncRange`. -/
@[expose] def SysRWScopeNoEnc : SysOp → Prop
  | .read op0 _ crn _ _ _ => NotImpDefEnc op0 crn
  | .write op0 op1 crn crm op2 _ => NotImpDefEnc op0 crn ∧ NotPmuTempxtEnc op0 op1 crn crm op2 ∧
      NotDbgTempxtEnc op0 op1 crn crm op2 ∧ NotGicTempxtEnc op0 op1 crn crm op2
  | _ => True

/-- `ExtraImpQ` without `EncRange`. -/
@[expose] def ExtraImpQS : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .sys op => SysRWScopeNoEnc op ∧ CfgScope u
  | _, _, _ => True

/-- **The land run scope** (decision 338): `LandScopeQImp` without the decoded field ranges. -/
@[expose] def LandScopeQS {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := LandScopeQ u c ∧ ExtraImpQS u c

/-- The census condition with the decoded field ranges. -/
@[expose] def CensusEncQ {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := CensusQ u c ∧ EncQ u c

theorem landScopeQImp_of {α : Type} (u : IsaWitness.Std.State) (c : Call α) (hS : LandScopeQS u c) (hE : EncQ u c) :
    LandScopeQImp u c := by
  obtain ⟨h1, h2⟩ := hS
  refine ⟨h1, ?_⟩
  cases c with
  | sys op =>
    cases op <;> simp only [ExtraImpQS, ExtraImpQ, SysRWScopeNoEnc, SysRWImpScope, SysRWScopeV2, EncQ] at h2 hE ⊢ <;>
      first | exact h2 | exact ⟨⟨hE, h2.1⟩, h2.2⟩ | exact ⟨⟨hE, h2.1⟩, h2.2⟩ | simp_all
  | _ => simp only [ExtraImpQS, ExtraImpQ] at h2 ⊢

/-- `CallArgs` is conjunctive in the call condition. -/
theorem callArgs_and {Q E : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop} :
    ∀ {p : Prog} {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs E G → p.CallArgs (fun u c => Q u c ∧ E u c) G
  | .done, _, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact callArgs_and h h'
  | .bump _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact callArgs_and h h'
  | .skip _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact callArgs_and h h'
  | .peek _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact fun v => callArgs_and (h v) (h' v)
  | .choose _ _ _, _, h, h' => by simp only [Prog.CallArgs] at h h' ⊢; exact fun v => callArgs_and (h v) (h' v)
  | .test _ _ _, _, h, h' => by
    simp only [Prog.CallArgs] at h h' ⊢; exact ⟨callArgs_and h.1 h'.1, callArgs_and h.2 h'.2⟩
  | .call _ _, _, h, h' => by
    simp only [Prog.CallArgs] at h h' ⊢
    exact ⟨fun s hs => ⟨h.1 s hs, h'.1 s hs⟩, fun v => callArgs_and (h.2 v) (h'.2 v)⟩
  | .raise _, _, _, _ => by simp only [Prog.CallArgs]

/-- **The census obligation for the decoded field ranges** (ct-1, decision 338): every case program of every inventory
form passes `EncRange` at its `MRS` / `MSR` calls. -/
abbrev EncCensus : Prop :=
  ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s c acc →
    ∀ f (w : FormWitness f), inv f = some w → ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).CallArgs @EncQ (fun _ => True)

theorem census_enc
    (census : ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3Hyp inv s c acc → PartTakenInventoryCensus2 @CensusQ inv) (hE : EncCensus) :
    ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3Hyp inv s c acc → PartTakenInventoryCensus2 @CensusEncQ inv := fun inv s c acc H f w hw => by
  obtain ⟨a, b, d, e, g⟩ := census inv s c acc H f w hw
  exact ⟨a, b, d, fun real _ _ cs hcs fields => callArgs_and (e real cs hcs fields) (hE inv s c acc H f w hw real cs hcs fields), g⟩

/-- **S3 part-taken, scoped, field ranges from the census** (decision 338). -/
theorem s3_partTaken_final_scoped_enc :
    type_of% (fun census drawsSafe (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (dcRes : DcLeavesRes) (sysRegT : SysRegCallsTImp) =>
      s3_partTaken_of_gaps2_scoped (Q := @CensusEncQ) (S := @LandScopeQS) (P := fun u c => PartTakenQ u c ∧ LandScopeQImp u c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1.1 (noDefect_of_callScope u c h2.1), landScopeQImp_of u c h2 h1.2⟩)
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
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.1.2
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
    s3_partTaken_of_gaps2_scoped (Q := @CensusEncQ) (S := @LandScopeQS) (P := fun u c => PartTakenQ u c ∧ LandScopeQImp u c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1.1 (noDefect_of_callScope u c h2.1), landScopeQImp_of u c h2 h1.2⟩)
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
          sysCalls_gap op hC hNT hW hWd ha64 hI hQ.1 hQ.2.1.2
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


end

end IsaWitness.Std.Cycle.Proof
