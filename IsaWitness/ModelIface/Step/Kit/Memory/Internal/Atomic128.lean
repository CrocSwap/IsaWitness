/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Defs.Atomic128
import IsaWitness.ModelIface.Step.Kit.Memory.Defs.Atomic128
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.ModelIface.Step.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: LSE128 128-bit Atomics (`LDCLRP`, `LDSETP`, `SWPP`)

Uses v2.5 `Call.query` (`bigEndianQuery`) for the post-`MemAtomic` `BigEndian` call.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.FeatureGate IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.Atomic128
noncomputable section

private theorem unknownBitsDirect_run (dsz : Nat) (m : BitVec dsz → SailM Unit)
    (k : BitVec dsz → Prog) (s : State)
    (hk : ∀ (v : BitVec dsz) (s' : State), s'.regs = s.regs → m v s' = (k v).run s') :
    ((__UNKNOWN_bits dsz >>= m) : SailM Unit) s = (Prog.choose 6 (.bits dsz) k).run s := by
  simp only [__UNKNOWN_bits, bind_assoc, Prog.run_choose, Undef.run]
  rw [bind_okS (occLabel_run 6 s)]
  show EStateM.bind _ _ _ = _
  have hnat : Sail.Int.toNatChecked (dsz : Int) = dsz := by simp [Sail.Int.toNatChecked]
  simp only [EStateM.bind, Functor.map, EStateM.map]
  revert hnat; generalize Sail.Int.toNatChecked (dsz : Int) = n; intro hnat; subst hnat
  cases h : undefined_bitvector_at (nextLabel 6 s) n (bumpState 6 s) with
  | ok v s' =>
    simp only [Sail.BitVec.castWidth_eq]
    have hreg : s'.regs = s.regs := by
      unfold undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt at h
      simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
                 EStateM.pure, EStateM.Result.ok.injEq] at h
      rw [← h.2]; rfl
    exact hk v s' hreg
  | error e s' => simp only [h]


theorem bigEndCfg_occ (site : Nat) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves bigEndCfg
        (PreSail.occLabel site : SailM ChoiceLabel) :=
      by
  intro s a t h; cases h; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.LdstKit.Atomic128.bigEndCfg_occ"
    in
source_success_projection_frame memAtomic128_bigEndCfg :
  (fun (va : BitVec 64) (cmp op : BitVec 128) (acc : AccessDescriptor) => MemAtomic va cmp op acc)
      using bigEndCfg

private theorem bigEndPre_of_cfg {s t : State} (h : bigEndCfg t = bigEndCfg s)
    (hp : bigEndPre s.regs) :
    bigEndPre t.regs := by
  simp only [bigEndCfg, Prod.mk.injEq] at h
  rcases h with ⟨he, hn, hf⟩
  rcases hp with ⟨h0, h1, h32, h64⟩
  refine ⟨he ▸ h0, hn ▸ h1, ?_, ?_⟩
  · unfold noAArch32Above at h32 ⊢; simp only [featureAt, hf] at h32 ⊢; exact h32
  · simp only [featureAt, hf] at h64 ⊢; exact h64

theorem atomic128Prog_reads (deadSite : Nat) (op : Lse128Op) (acquire release : Bool)
    (Rn Rt Rt2 : BitVec 5) :
    (atomic128Prog deadSite op acquire release Rn Rt Rt2).Reads ldstReads :=
  .bump <|
  .peek (fun _ _ h => storeData_agree 64 Rt h) fun _ =>
  .peek (fun _ _ h => storeData_agree 64 Rt2 h) fun _ =>
  accAtomicOpProg_reads op.toMem acquire release (Rn.toNat != 31) fun _ =>
  baseProg_reads Rn fun _ =>
  bigEndProg_reads fun _ =>
  .choose fun _ =>
  .call (fun _ _ _ => rfl) fun _ =>
  bigEndProg_reads fun be2 => by
    cases be2
    · exact setX_reads Rt _ (setX_reads Rt2 _ .done)
    · exact setX_reads Rt _ (setX_reads Rt2 _ .done)

private theorem setX64_pair_run (Rt Rt2 : BitVec 5) (v1 v2 : BitVec 64) (s : State) :
    (X_set Rt.toNat 64 v1 >>= fun _ => X_set Rt2.toNat 64 v2) s =
      (setX Rt v1 (setX Rt2 v2 .done)).run s := by
  simp only [setX, Prog.run_setRegs, Prog.run_done]
  refine (bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rt.toNat v1 s Rt.isLt)).trans ?_
  have h1 : (if Rt.toNat = 31 then s else
      { s with regs := { s.regs with gpr := s.regs.gpr.setIfInBounds Rt.toNat v1 } }) =
      { s with regs := writeX64 Rt v1 s.regs } := by
    by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
  rw [h1]
  refine (IsaWitness.Std.Regs.x_write64_total_spec Rt2.toNat v2 _ Rt2.isLt).trans ?_
  congr 1
  by_cases hz2 : Rt2.toNat = 31 <;> simp [writeX64, hz2]

private theorem atomic128Body_run (deadSite : Nat) (op : Lse128Op) (acquire release : Bool)
    (Rn Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    ((occLabel deadSite >>= fun __l => undefined_bitvector_at __l 64) >>= fun _ =>
      X_read Rt.toNat 64 >>= fun value1_name =>
      X_read Rt2.toNat 64 >>= fun value2_name =>
      CreateAccDescAtomicOp op.toMem acquire release (Rn.toNat != 31) >>= fun accdesc =>
      (if (Rn.toNat == 31) = true then (do CheckSPAlignment (); SP_read ()) else X_read Rn.toNat 64)
          >>= fun address =>
      BigEndian accdesc.acctype >>= fun w__2 =>
      __UNKNOWN_bits 128 >>= fun comparevalue =>
      MemAtomic address comparevalue
        (if w__2 = true then value1_name +++ value2_name else value2_name +++ value1_name) accdesc
            >>= fun data =>
      BigEndian accdesc.acctype >>= fun w__3 =>
      if w__3 = true then
        X_set Rt.toNat 64 (Sail.BitVec.extractLsb data 127 64) >>= fun _ =>
          X_set Rt2.toNat 64 (Sail.BitVec.extractLsb data 63 0)
      else
        X_set Rt.toNat 64 (Sail.BitVec.extractLsb data 63 0) >>= fun _ =>
          X_set Rt2.toNat 64 (Sail.BitVec.extractLsb data 127 64)) s =
    (atomic128Prog deadSite op acquire release Rn Rt Rt2).run s := by
  unfold atomic128Prog
  simp only [Prog.run_bump, Prog.run_peek, accAtomicOpProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState deadSite s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState deadSite s) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS
          (IsaWitness.Std.Regs.x_read64_total_spec Rt.toNat (bumpState deadSite s) Rt.isLt)).trans
          ?_
  refine (bind_okS
          (IsaWitness.Std.Regs.x_read64_total_spec Rt2.toNat (bumpState deadSite s) Rt2.isLt)).trans
          ?_
  have hv1 : (if Rt.toNat = 31 then 0#64 else ((bumpState deadSite s).regs.gpr[Rt.toNat]?).getD 0) =
      storeData 64 Rt (bumpState deadSite s).regs := by
    by_cases hz : Rt.toNat = 31 <;> simp [storeData, hz]
  have hv2 : (if Rt2.toNat = 31 then 0#64 else ((bumpState deadSite s).regs.gpr[Rt2.toNat]?).getD 0)
      =
      storeData 64 Rt2 (bumpState deadSite s).regs := by
    by_cases hz : Rt2.toNat = 31 <;> simp [storeData, hz]
  rw [hv1, hv2]
  refine (bind_okS (createAccDescAtomicOp_run op.toMem acquire release (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady
      (skipState (accSites (bumpState deadSite s).regs) (bumpState 769 (bumpState deadSite s))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm1
  refine baseProg_run Rn _ _ _ hmt fun addr t' hreg => ?_
  have hm2 : MemReady t' := memReady_of_regs_eq hreg hmt
  have hacc_t :
      (accAtomicOp0 op.toMem acquire release (Rn.toNat != 31) (adDraw (bumpState deadSite s))
      (bumpState deadSite s).regs).acctype = .AccessType_GPR := by
    simp [accAtomicOp0, newAccDescGPR0]
  rw [hacc_t]
  refine bigEndProg_run .AccessType_GPR (by decide) _ _ t' hm2 ?_
  refine unknownBitsDirect_run 128 _ _ (bigEndState t') fun cmpVal s2 hreg2 => ?_
  simp only [Prog.run_call, Call.run, Mem.Call.run]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i data s3 hmem
    have hpre2 : bigEndPre s2.regs := by
      rw [hreg2, bigEndState_regs]
      exact ⟨hm2.el0, hm2.nRW, hm2.noAArch32Above, hm2.aa64el0⟩
    have hpre3 : bigEndPre s3.regs :=
      bigEndPre_of_cfg (memAtomic128_bigEndCfg addr cmpVal _ _ s2 data s3 hmem) hpre2
    have hst3 : skipState (regime0Sites (bumpState 739 s3).regs ++ [667]) (bumpState 739 s3) =
        bigEndState s3 :=
      by
      rw [skipState_append]; rfl
    simp only [hmem, bigEndProg, Prog.run_bump, Prog.run_skip, hst3, Prog.run_peek,
               bigEndState_regs]
    refine (bind_okS (bigEndian_run' .AccessType_GPR (by decide) s3 hpre3)).trans ?_
    cases bigEnd0 s3.regs
    · exact setX64_pair_run Rt Rt2 _ _ (bigEndState s3)
    · exact setX64_pair_run Rt Rt2 _ _ (bigEndState s3)
  · rename_i e s3 hmem
    simp only [hmem]

theorem ldclrp_run (acquire release : Bool) (Rn Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_ld_128_ldclrp acquire Rn.toNat .MemAtomicOp_BIC release
      Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (atomic128Prog 4437 .clr acquire release Rn Rt Rt2).run s :=
  atomic128Body_run 4437 .clr acquire release Rn Rt Rt2 s hm

theorem ldsetp_run (acquire release : Bool) (Rn Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_ld_128_ldsetp acquire Rn.toNat .MemAtomicOp_ORR release
      Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (atomic128Prog 4581 .set acquire release Rn Rt Rt2).run s :=
  atomic128Body_run 4581 .set acquire release Rn Rt Rt2 s hm

theorem swpp_run (acquire release : Bool) (Rn Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_swp_128 acquire Rn.toNat release
      Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (atomic128Prog 5018 .swp acquire release Rn Rt Rt2).run s :=
  atomic128Body_run 5018 .swp acquire release Rn Rt Rt2 s hm

theorem lse128DecodeProg_reads (bti : Bool) (Rt Rt2 : BitVec 5) (preEodSite : Option Nat) {p : Prog}
    (hp : p.Reads ldstReads) :
    (lse128DecodeProg bti Rt Rt2 preEodSite p).Reads ldstReads :=
  .test (fun _ _ h => IsaWitness.Std.FeatureGate.feature_agree .FEAT_LSE128 h
    (List.mem_append_right _ (by decide)))
    (by
      split
      · exact eodW_reads btiReads_sub_ldstReads bti (.raise fun _ _ _ => rfl)
      · cases preEodSite
        · exact eodW_reads btiReads_sub_ldstReads bti hp
        · exact .bump (eodW_reads btiReads_sub_ldstReads bti hp))
    (eodW_reads btiReads_sub_ldstReads bti (.raise fun _ _ _ => rfl))

theorem lse128Decode_run_draw (bti : Bool) (Rt Rt2 : BitVec 5) (site : Nat)
    (deadDraw : SailM MemAtomicOp) (m : SailM Unit) (p : Prog) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hdead : ∃ v, deadDraw s = .ok v (bumpState site s))
    (hm : m (bumpState site s) = p.run (bumpState site s)) :
    (HaveLSE128 () >>= fun w__0 =>
      if (!w__0) = true then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else if (Rt == 31#5) = true then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else if (Rt2 == 31#5) = true then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else deadDraw >>= fun _ => do __ArmCertEndOfDecode (); m) s =
      (lse128DecodeProg bti Rt Rt2 (some site) p).run s := by
  unfold HaveLSE128 lse128DecodeProg
  rw [Prog.run_test]
  refine (bind_okS (feature_run .FEAT_LSE128 s)).trans ?_
  cases hfeat : featureAt s.regs .FEAT_LSE128
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact eod_bind bti _ _ s hb nrw aa64 rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ht1 : (Rt == 31#5)
    · cases ht2 : (Rt2 == 31#5)
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Prog.run_bump]
        refine (bind_dead deadDraw _ s (bumpState site s) default hdead (fun _ _ => rfl)).trans ?_
        exact eod_bind bti _ _ (bumpState site s) hb nrw aa64 hm
      · simp only [Bool.false_or, ↓reduceIte]
        exact eod_bind bti _ _ s hb nrw aa64 rfl
    · simp only [Bool.true_or, ↓reduceIte]
      exact eod_bind bti _ _ s hb nrw aa64 rfl

theorem lse128Decode_run_nodraw (bti : Bool) (Rt Rt2 : BitVec 5)
    (m : SailM Unit) (p : Prog) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hm : m s = p.run s) :
    (HaveLSE128 () >>= fun w__0 =>
      if (!w__0) = true then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else if (Rt == 31#5) = true then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else if (Rt2 == 31#5) = true then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
      else do __ArmCertEndOfDecode (); m) s =
      (lse128DecodeProg bti Rt Rt2 none p).run s := by
  unfold HaveLSE128 lse128DecodeProg
  rw [Prog.run_test]
  refine (bind_okS (feature_run .FEAT_LSE128 s)).trans ?_
  cases hfeat : featureAt s.regs .FEAT_LSE128
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact eod_bind bti _ _ s hb nrw aa64 rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ht1 : (Rt == 31#5)
    · cases ht2 : (Rt2 == 31#5)
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact eod_bind bti _ _ s hb nrw aa64 hm
      · simp only [Bool.false_or, ↓reduceIte]
        exact eod_bind bti _ _ s hb nrw aa64 rfl
    · simp only [Bool.true_or, ↓reduceIte]
      exact eod_bind bti _ _ s hb nrw aa64 rfl


end
end IsaWitness.Std.LdstKit.Atomic128
