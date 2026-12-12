module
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
public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS

/-! # `s3_partTaken_final_scoped_imp` (DISPRES W11, proposal (a))

`s3_partTaken_final_scoped` with the decision-173 run scope widened to the terminal `MRS` / `MSR` calls: their encodings
are outside the IMPLEMENTATION DEFINED system-register space (`SysImpOut`), as the signed word amendment `ImpDefSysWord`
already makes them for every L1 run. New file only. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The terminal `MRS` / `MSR` calls outside the IMPLEMENTATION DEFINED space. -/
@[expose] abbrev SysRWImpScope : SysOp → Prop := SysRWScopeV2

/-- `PMUSERENR_EL0.SW` from the configuration atom (the accessor form). -/
theorem pmuSw_get_of_atom' {r : Regs} (h : pmuSwAtom.holds r = true) :
    _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get r) = 0#1 := by
  have e : (r.bank_BitVec_64 .PMUSERENR_EL0).extractLsb' 1 1 = 0#1 := by simpa [pmuSwAtom, Atom.holds] using h
  unfold _get_PMUSERENR_EL0_Type_SW
  simp only [Register.PMUSERENR_EL0, Regs.ref_BitVec_64]
  exact e

/-- `MDSCR_EL1.TDCC = 1`: EL0 debug-communications accesses trap (decision 331; Linux initialises `MDSCR_EL1` to `TDCC`
only). -/
@[expose] def tdccAtom : Atom := .sys64 .MDSCR_EL1 12 1 1#1

/-- **The kernel-maintained configuration at a system-register call** (decisions 315, 316, 321, recast pointwise): at the
call's own state, `MDSCR_EL1.EnSPM = 0`, `PMUSERENR_EL0.SW = 0`, and no `FEAT_S1PIE` / `FEAT_S1POE`, and `MDSCR_EL1.TDCC = 1` (decision 331). A statement about
the actual run, so satisfiable (every Linux state on GB10); the land theorem takes it as run scope, not as a premise
about all `S3Hyp` states. -/
@[expose] def CfgScope (u : IsaWitness.Std.State) : Prop :=
  enSpmAtom.holds u.regs = true ∧ pmuSwAtom.holds u.regs = true ∧
    featureAt u.regs .FEAT_S1PIE = false ∧ featureAt u.regs .FEAT_S1POE = false ∧ tdccAtom.holds u.regs = true

/-- The extra conjunct of the widened scope, per call: `MRS` / `MSR` outside the IMPDEF space, and the configuration at
every system-register call. -/
@[expose] def ExtraImpQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .sys op => SysRWImpScope op ∧ CfgScope u
  | _, _, _ => True

/-- The land run scope, widened (proposal (a)): `LandScopeQ` and `MRS` / `MSR` outside the IMPDEF space. -/
@[expose] def LandScopeQImp {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := LandScopeQ u c ∧ ExtraImpQ u c

/-- Gap 11R in the binder shape of `sysRegCallsT` at the widened scope: the system-register calls run, given the call's
`PartTakenQ` and `LandScopeQImp` (so `MRS` / `MSR` encodings outside the IMPDEF space). -/
abbrev SysRegCallsTImp : Prop :=
  ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtx W sX → PartTakenTerm (Call.sys op) →
    (∀ f o, op ≠ .writePState f o) →
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
    UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u →
    (PartTakenQ u (.sys op) ∧ LandScopeQImp u (.sys op)) →
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u)

/-- A 64-bit bank register outside the gap footprint bound is in no gap footprint. -/
theorem b64_not_mem_of_gapCtx {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX) (k : Bank_BitVec_64)
    (hk : Loc.bBitVec_64 k ∉ gapFpBound) : Loc.bBitVec_64 k ∉ W := fun h => hk (mem_gapFpBound_of_gapCtx hC _ h)

/-- `PMUSERENR_EL0.SW = 0` at every call state of the gap (the body of surge-stageb's `PerfSwOffAt`). -/
@[expose] def PmuSwOffAt (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ u : IsaWitness.Std.State, ExecInvW W sX u → _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1

/-- `SpmOffAt` from the configuration at ONE call state of the gap (`MDSCR_EL1` is outside every gap footprint). -/
theorem spmOffAt_of_call {W : Footprint} {sX u0 : IsaWitness.Std.State} (hC : GapCtx W sX) (hI : ExecInvW W sX u0)
    (h : enSpmAtom.holds u0.regs = true) : SysGen.SpmOffAt W sX := fun u hu => by
  have hb := b64_not_mem_of_gapCtx hC .MDSCR_EL1 (by decide +kernel)
  have e0 : (u0.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 34 1 = 0#1 := by simpa [enSpmAtom, Atom.holds] using h
  have h1 := execInvW_b64 hI .MDSCR_EL1 hb
  have h2 := execInvW_b64 hu .MDSCR_EL1 hb
  unfold SysGen.SpmUserAccessOff _get_MDSCR_EL1_Type_EnSPM
  simp only [Register.MDSCR_EL1, Regs.ref_BitVec_64]
  rw [h2, ← h1]
  exact e0

/-- `PmuSwOffAt` from the configuration at ONE call state of the gap (`PMUSERENR_EL0` is outside every gap footprint). -/
theorem pmuSwOffAt_of_call {W : Footprint} {sX u0 : IsaWitness.Std.State} (hC : GapCtx W sX) (hI : ExecInvW W sX u0)
    (h : pmuSwAtom.holds u0.regs = true) : PmuSwOffAt W sX := fun u hu => by
  have hb := b64_not_mem_of_gapCtx hC .PMUSERENR_EL0 (by decide +kernel)
  have e0 := pmuSw_get_of_atom' h
  unfold _get_PMUSERENR_EL0_Type_SW at e0 ⊢
  simp only [Register.PMUSERENR_EL0, Regs.ref_BitVec_64] at e0 ⊢
  rw [execInvW_b64 hu .PMUSERENR_EL0 hb, ← execInvW_b64 hI .PMUSERENR_EL0 hb]
  exact e0

/-- An atom on `MDSCR_EL1` at one call state of the gap holds at the gap's pre-decode state (`MDSCR_EL1` is outside every
gap footprint). -/
theorem mdscrAtom_atSX {W : Footprint} {sX u0 : IsaWitness.Std.State} (hC : GapCtx W sX) (hI : ExecInvW W sX u0)
    {lo w : Nat} {v : BitVec w} (h : (Atom.sys64 .MDSCR_EL1 lo w v).holds u0.regs = true) :
    (Atom.sys64 .MDSCR_EL1 lo w v).holds sX.regs = true := by
  have hb := b64_not_mem_of_gapCtx hC .MDSCR_EL1 (by decide +kernel)
  simp only [Atom.holds] at h ⊢
  rw [← execInvW_b64 hI .MDSCR_EL1 hb]
  exact h

/-- **TDCC at every call state** (decision 334, for ct-1's `SysGen.TdccOnAt W sX`, which unfolds to exactly this):
from the TDCC atom at the gap's pre-decode state (`MDSCR_EL1` is outside every gap footprint). -/
theorem tdccOnAt_of_atom {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX)
    (h : tdccAtom.holds sX.regs = true) :
    ∀ u : IsaWitness.Std.State, ExecInvW W sX u → _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get u.regs) = 1#1 :=
  fun u hu => by
    have hb := b64_not_mem_of_gapCtx hC .MDSCR_EL1 (by decide +kernel)
    have e0 : (sX.regs.bank_BitVec_64 .MDSCR_EL1).extractLsb' 12 1 = 1#1 := by simpa [tdccAtom, Atom.holds] using h
    unfold _get_MDSCR_EL1_Type_TDCC
    simp only [Register.MDSCR_EL1, Regs.ref_BitVec_64]
    rw [execInvW_b64 hu .MDSCR_EL1 hb]
    exact e0

/-- **The closed dispatch fact, per state** (the interface of `Dispatch/Closed.lean`, pointwise): from the gap context
and the configuration at the gap's states (no premise about all `S3Hyp` states). -/
abbrev SysRegDispatchClosedPt : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtx W sX → WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → SysGen.SpmOffAt W sX → PmuSwOffAt W sX →
    featureAt sX.regs .FEAT_S1PIE = false → featureAt sX.regs .FEAT_S1POE = false → tdccAtom.holds sX.regs = true →
    SysRegDispatchOKV2 W sX

/-- The pointwise closed fact gives Gap 11R at the widened scope: the configuration comes from the call's scope. -/
theorem sysRegCallsTImp_of_closedPt (closed : SysRegDispatchClosedPt) : SysRegCallsTImp :=
  fun op hC hT hne hW hD ha64 _ _ _ hI hQ => by
    have hx : SysRWImpScope op ∧ CfgScope _ := hQ.2.2
    obtain ⟨hsc, hspm, hpmu, hpie, hpoe, htdcc⟩ := hx
    exact sysRegCallsT_gapV2 op hT hne hI
      (closed hC hW hD ha64 (spmOffAt_of_call hC hI hspm) (pmuSwOffAt_of_call hC hI hpmu)
        ((execInvW_featureAt_eq hI _).symm.trans hpie) ((execInvW_featureAt_eq hI _).symm.trans hpoe)
        (mdscrAtom_atSX hC hI htdcc))
      (sysRegTScope_of_partTakenQ op hQ.1) hsc

/-- The V1 dispatch residual gives the widened-scope fact (compatibility; the V2 statement replaces it). -/
theorem sysRegCallsTImp_of_dispRes (dispRes : SysRegDispatchRes) : SysRegCallsTImp :=
  sysRegCallsT_of_dispatchQS (S := @LandScopeQImp) dispRes

/-- **S3 part-taken, scoped, IMPDEF `MRS` / `MSR` out of scope** (DISPRES W11, decision 320): `s3_partTaken_final_scoped`
with `S := LandScopeQImp` and the Gap 11R fact `sysRegCallsT` as a binder (`SysRegCallsTImp`). -/
theorem s3_partTaken_final_scoped_imp :
    type_of% (fun census drawsSafe (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (dcRes : DcLeavesRes) (sysRegT : SysRegCallsTImp) =>
      s3_partTaken_of_gaps2_scoped (Q := @CensusQ) (S := @LandScopeQImp) (P := fun u c => PartTakenQ u c ∧ LandScopeQImp u c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1 (noDefect_of_callScope u c h2.1), h2⟩)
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
    s3_partTaken_of_gaps2_scoped (Q := @CensusQ) (S := @LandScopeQImp) (P := fun u c => PartTakenQ u c ∧ LandScopeQImp u c)
        (census := census) (drawsSafe := drawsSafe) (hP := fun u c h1 h2 => ⟨h1 (noDefect_of_callScope u c h2.1), h2⟩)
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
