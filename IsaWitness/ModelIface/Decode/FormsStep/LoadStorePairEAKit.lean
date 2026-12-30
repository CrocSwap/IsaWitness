/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairKit
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairBigEndCfg

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit.BigEnd (bigEnd0 bigEndPre bigEndState bigEndProg)
open IsaWitness.Std.Mem (accAtomicOpProg accAtomicOp0 accExLDSTProg accExLDST0 accSites adDraw
  newAccDescGPR0)
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit
open IsaWitness.ModelIface.ModelFacts.Add.AccDescAtomicOp.Facts
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg
open IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit

variable
  [IsaWitness.ModelIface.ModelFacts.Add.AccDescAtomicOp.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

/-! ## Shared helpers -/

private theorem bigEndPre_of_cfg {s t : State} (h : bigEndCfg t = bigEndCfg s)
    (hp : bigEndPre s.regs) : bigEndPre t.regs := by
  simp only [bigEndCfg, Prod.mk.injEq] at h
  rcases h with ⟨he, hn, hf⟩
  rcases hp with ⟨h0, h1, h32, h64⟩
  refine ⟨he ▸ h0, hn ▸ h1, ?_, ?_⟩
  · unfold noAArch32Above at h32 ⊢; simp only [featureAt, hf] at h32 ⊢; exact h32
  · simp only [featureAt, hf] at h64 ⊢; exact h64

private theorem bigEndPre_of_readCfg {s t : State} (h : UserView.readCfg t = UserView.readCfg s)
    (hp : bigEndPre s.regs) : bigEndPre t.regs := by
  simp only [UserView.readCfg, Prod.mk.injEq] at h
  rcases h with ⟨he, hn, -, hf, -⟩
  rcases hp with ⟨h0, h1, h32, h64⟩
  refine ⟨he ▸ h0, hn ▸ h1, ?_, ?_⟩
  · unfold noAArch32Above at h32 ⊢; simp only [featureAt, hf] at h32 ⊢; exact h32
  · simp only [featureAt, hf] at h64 ⊢; exact h64

private theorem unknownBitsDirect_run (dsz : Nat) (m : BitVec dsz → SailM Unit)
    (k : BitVec dsz → Prog) (s : State)
    (hk : ∀ (v : BitVec dsz) (s' : State), s'.regs = s.regs → m v s' = (k v).run s') :
    ((__UNKNOWN_bits dsz >>= m) : SailM Unit) s = (Prog.choose 6 (.bits dsz) k).run s := by
  simp only [__UNKNOWN_bits, bind_assoc, run_choose, Undef.run]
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

private theorem xReadBits_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (R : BitVec 5)
    (m : BitVec dsz → SailM Unit) (k : BitVec dsz → Prog) (s : State)
    (hk : m (storeData dsz R s.regs) s = (k (storeData dsz R s.regs)).run s) :
    ((X_read R.toNat dsz >>= m) : SailM Unit) s = (Prog.peek (storeData dsz R) k).run s := by
  simp only [run_peek]
  rcases hd with rfl | rfl
  · refine (bind_okS (x_read32_total_spec R.toNat s R.isLt)).trans ?_
    have hv : (if R.toNat = 31 then 0#32
        else BitVec.extractLsb 31 0 (s.regs.gpr[R.toNat]?.getD 0)) =
        storeData 32 R s.regs := by
      by_cases hz : R.toNat = 31 <;> simp [storeData, hz, Sail.BitVec.extractLsb]
    rw [hv]; exact hk
  · refine (bind_okS (x_read64_total_spec R.toNat s R.isLt)).trans ?_
    have hv : (if R.toNat = 31 then 0#64 else s.regs.gpr[R.toNat]?.getD 0) =
        storeData 64 R s.regs := by
      by_cases hz : R.toNat = 31 <;> simp [storeData, hz]
    rw [hv]; exact hk

private theorem exclBaseProg_run_mr (Rn : BitVec 5) (rn_unknown : Bool)
    (m : BitVec 64 → SailM Unit) (k : BitVec 64 → Prog) (s : State) (hm : MemReady s)
    (htail : ∀ (addr : BitVec 64) (t : State), MemReady t → m addr t = (k addr).run t) :
    (((if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
       else if (rn_unknown : Bool) then __UNKNOWN_bits 64
       else X_read Rn.toNat 64) >>= m) : SailM Unit) s = (exclBaseProg Rn rn_unknown k).run s := by
  unfold exclBaseProg baseProg
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, bind_assoc]
    refine spCheckProg_run _ _ s hm.el0 hm.noAArch32Above hm.aa64el0 ?_
    have hm1 : MemReady (spCheckState s) :=
      memReady_regs (by simp [spCheckState, skipState_regs, bump_regs]) hm
    simp only [run_peek]
    refine (bind_okS (sp_read_el0 _ hm1.el0)).trans ?_
    exact htail _ _ hm1
  · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
    simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
    cases rn_unknown
    · simp only [Bool.false_eq_true, ↓reduceIte, run_peek]
      refine (bind_okS (x_read64_total_spec Rn.toNat s Rn.isLt)).trans ?_
      have hv : (if Rn.toNat = 31 then 0#64 else s.regs.gpr[Rn.toNat]?.getD 0) =
          rd64 Rn s.regs := by
        simp [rd64, hn]
      rw [hv]; exact htail _ _ hm
    · simp only [↓reduceIte]
      exact unknownBitsDirect_run 64 m k s fun v s' hr => htail v s' (memReady_regs hr hm)

/-! ## Atomic128 (`LDCLRP`, `LDSETP`, `SWPP`) -/

inductive Lse128Op where
  | clr | set | swp
  deriving DecidableEq

def Lse128Op.toMem : Lse128Op → MemAtomicOp
  | .clr => .MemAtomicOp_BIC
  | .set => .MemAtomicOp_ORR
  | .swp => .MemAtomicOp_SWP

def atomic128Prog (deadSite : Nat) (op : Lse128Op) (acquire release : Bool)
    (Rn Rt Rt2 : BitVec 5) : Prog :=
  .bump deadSite <|
  .peek (storeData 64 Rt) fun v1 =>
  .peek (storeData 64 Rt2) fun v2 =>
  accAtomicOpProg op.toMem acquire release (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  bigEndProg fun be1 =>
  let storeVal : BitVec 128 := if be1 then v1 +++ v2 else v2 +++ v1
  .choose 6 (.bits 128) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal storeVal
    { acc with noret := Rt.toNat == 31 || Rt2.toNat == 31 })) fun data =>
  bigEndProg fun be2 =>
  if be2 then
    setX Rt (Sail.BitVec.extractLsb data 127 64)
      (setX Rt2 (Sail.BitVec.extractLsb data 63 0) .done)
  else
    setX Rt (Sail.BitVec.extractLsb data 63 0)
      (setX Rt2 (Sail.BitVec.extractLsb data 127 64) .done)

def lse128DecodeProg (bti : Bool) (Rt Rt2 : BitVec 5) (preEodSite : Option Nat)
    (p : Prog) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LSE128)
    (if (Rt == 31#5) || (Rt2 == 31#5) then
      eodW bti (.raise fun _ => .Error_Undefined ())
    else match preEodSite with
      | some site => .bump site (eodW bti p)
      | none => eodW bti p)
    (eodW bti (.raise fun _ => .Error_Undefined ()))

private theorem setX64_pair_run (Rt Rt2 : BitVec 5) (v1 v2 : BitVec 64) (s : State) :
    (X_set Rt.toNat 64 v1 >>= fun _ => X_set Rt2.toNat 64 v2) s =
      (setX Rt v1 (setX Rt2 v2 .done)).run s := by
  simp only [setX, run_setRegs, run_done]
  refine (bind_okS (x_write64_total_spec Rt.toNat v1 s Rt.isLt)).trans ?_
  have h1 : (if Rt.toNat = 31 then s else
      let g := s.regs.gpr.setIfInBounds Rt.toNat v1
      { s with regs := { s.regs with gpr := g } }) =
      { s with regs := writeX64 Rt v1 s.regs } := by
    by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
  rw [h1]
  refine (x_write64_total_spec Rt2.toNat v2 _ Rt2.isLt).trans ?_
  congr 1
  by_cases hz2 : Rt2.toNat = 31 <;> simp [writeX64, hz2]

private theorem atomic128Body_run (deadSite : Nat) (op : Lse128Op) (acquire release : Bool)
    (Rn Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    ((occLabel deadSite >>= fun w__0 =>
      undefined_bitvector_at w__0 64 >>= fun _ =>
      X_read Rt.toNat 64 >>= fun value1_name =>
      X_read Rt2.toNat 64 >>= fun value2_name =>
      CreateAccDescAtomicOp op.toMem acquire release (Rn.toNat != 31) >>= fun accdesc =>
      (if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
       else X_read Rn.toNat 64) >>= fun address =>
      BigEndian accdesc.acctype >>= fun w__2 =>
      __UNKNOWN_bits 128 >>= fun comparevalue =>
      MemAtomic address comparevalue
        (if w__2 = true then value1_name +++ value2_name else value2_name +++ value1_name)
        { accdesc with noret := Rt.toNat == 31 || Rt2.toNat == 31 } >>= fun data =>
      BigEndian accdesc.acctype >>= fun w__3 =>
      if w__3 = true then
        X_set Rt.toNat 64 (Sail.BitVec.extractLsb data 127 64) >>= fun _ =>
          X_set Rt2.toNat 64 (Sail.BitVec.extractLsb data 63 0)
      else
        X_set Rt.toNat 64 (Sail.BitVec.extractLsb data 63 0) >>= fun _ =>
          X_set Rt2.toNat 64 (Sail.BitVec.extractLsb data 127 64)) s) =
    (atomic128Prog deadSite op acquire release Rn Rt Rt2).run s := by
  unfold atomic128Prog
  simp only [run_bump, run_peek, accAtomicOpProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState deadSite s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState deadSite s) := memReady_regs (s := s) rfl hm
  refine (bind_okS (x_read64_total_spec Rt.toNat (bumpState deadSite s) Rt.isLt)).trans ?_
  refine (bind_okS (x_read64_total_spec Rt2.toNat (bumpState deadSite s) Rt2.isLt)).trans ?_
  have hv1 : (if Rt.toNat = 31 then 0#64 else ((bumpState deadSite s).regs.gpr[Rt.toNat]?).getD 0) =
      storeData 64 Rt (bumpState deadSite s).regs := by
    by_cases hz : Rt.toNat = 31 <;> simp [storeData, hz]
  have hv2 : (if Rt2.toNat = 31 then 0#64
      else ((bumpState deadSite s).regs.gpr[Rt2.toNat]?).getD 0) =
      storeData 64 Rt2 (bumpState deadSite s).regs := by
    by_cases hz : Rt2.toNat = 31 <;> simp [storeData, hz]
  rw [hv1, hv2]
  refine (bind_okS (createAccDescAtomicOp_run op.toMem acquire release (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState deadSite s).regs)
      (bumpState 769 (bumpState deadSite s))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm1
  refine baseProg_run Rn _ _ _ hmt fun addr t' hreg => ?_
  have hm2 : MemReady t' := memReady_regs hreg hmt
  have hacc_t : (accAtomicOp0 op.toMem acquire release (Rn.toNat != 31)
      (adDraw (bumpState deadSite s)) (bumpState deadSite s).regs).acctype = .AccessType_GPR := by
    simp [accAtomicOp0, newAccDescGPR0]
  rw [hacc_t]
  refine bigEndProg_run .AccessType_GPR (by decide) _ _ t' hm2 ?_
  refine unknownBitsDirect_run 128 _ _ (bigEndState t') fun cmpVal s2 hreg2 => ?_
  simp only [run_call, Call.run, Mem.Call.run]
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
        bigEndState s3 := by
      rw [skipState_append]; rfl
    simp only [hmem, bigEndProg, run_bump, run_skip, hst3, run_peek, bigEndState_regs]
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
  rw [run_test]
  refine (bind_okS (feature_run .FEAT_LSE128 s)).trans ?_
  cases hfeat : featureAt s.regs .FEAT_LSE128
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact eod_bind bti _ _ s hb nrw aa64 rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ht1 : (Rt == 31#5)
    · cases ht2 : (Rt2 == 31#5)
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, run_bump]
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
  rw [run_test]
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

/-! ## Exclusive Pair Loads (`LDXP`, `LDAXP`) -/

def exclArBit (acqrel : Bool) : BitVec 1 := if acqrel then 1#1 else 0#1

def dbytesEA (dsz : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv dsz 8)

def exclLoadPairProg (acqrel : Bool) (elsz : Nat) (rt_unknown : Bool)
    (Rn Rt Rt2 : BitVec 5) : Prog :=
  let spe := speExtendedTail (exclArBit acqrel) 1#1 0#1 true
  .bump 4433 <| .bump 4434 <|
  accExLDSTProg .MemOp_LOAD acqrel (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.setExclusive addr (dbytesEA (elsz * 2)))) fun _ =>
  if rt_unknown then
    if elsz = 32 then
      .choose 6 (.bits 64) fun v => setX Rt v spe
    else
      .call (fun _ => .defect .ldxpOverlap128) fun _ => .done
  else
    if elsz = 32 then
      .call (fun _ => .mem (.read addr 8 acc)) fun data =>
      bigEndProg fun be =>
      if be then
        setX Rt (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 63 32) 64)
          (setX Rt2 (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 31 0) 64) spe)
      else
        setX Rt (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 31 0) 64)
          (setX Rt2 (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb data 63 32) 64) spe)
    else
      let reads64 : Prog :=
        .call (fun _ => .mem (.read (BitVec.addInt addr 0) 8 acc)) fun w13 =>
        setX Rt w13
          (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8 acc)) fun w14 =>
            setX Rt2 w14 spe)
      if !(IsAligned__1 addr 16) then
        .call (fun _ => .exc (.alignmentAbort addr acc)) fun _ => reads64
      else
        reads64

def exclLoadPairCUProg (bti : Bool) (acqrel : Bool) (elsz : Nat)
    (Rn Rt Rt2 : BitVec 5) : Prog :=
  cuStep 1197 (Rt.toNat == Rt2.toNat) bti fun rt_unk =>
    eodW bti (exclLoadPairProg acqrel elsz rt_unk Rn Rt Rt2)

private theorem setX32_pair_spe_run (acqrel : Bool) (Rt Rt2 : BitVec 5)
    (v1 v2 : BitVec 32) (s : State) :
    (X_set Rt.toNat 32 v1 >>= fun _ => X_set Rt2.toNat 32 v2 >>= fun _ =>
      readReg Register.SPESampleInFlight >>= fun w__15 =>
        if w__15 = true then SPESampleExtendedLoadStore (exclArBit acqrel) 1#1 0#1 true
        else pure ()) s =
      (setX Rt (Sail.BitVec.zeroExtend v1 64)
        (setX Rt2 (Sail.BitVec.zeroExtend v2 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 true))).run s := by
  simp only [setX, run_setRegs]
  refine (bind_okS (x_write32_total_spec Rt.toNat v1 s Rt.isLt)).trans ?_
  have h1 : (if Rt.toNat = 31 then s else
      let g := s.regs.gpr.setIfInBounds Rt.toNat (Sail.BitVec.zeroExtend v1 64)
      { s with regs := { s.regs with gpr := g } }) =
      { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v1 64) s.regs } := by
    by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
  rw [h1]
  refine (bind_okS (x_write32_total_spec Rt2.toNat v2 _ Rt2.isLt)).trans ?_
  by_cases hz2 : Rt2.toNat = 31
  · simp only [hz2, ↓reduceIte, writeX64]
    exact speExtendedTail_run (exclArBit acqrel) 1#1 0#1 true _
  · simp only [hz2, ↓reduceIte, writeX64]
    exact speExtendedTail_run (exclArBit acqrel) 1#1 0#1 true _

theorem exclLoadPair_run (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (rt_unknown : Bool) (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_LOAD
      Rn.toNat true elsz false rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (exclLoadPairProg acqrel elsz rt_unknown Rn Rt Rt2).run s := by
  unfold execute_aarch64_instrs_memory_exclusive_pair exclLoadPairProg
  simp only [run_bump, accExLDSTProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4433 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4433 s) (bumpState 4434 (bumpState 4433 s)) default
    ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4434 (bumpState 4433 s)) :=
    memReady_regs (by simp [bump_regs]) hm
  refine (bind_okS (createAccDescExLDST_run .MemOp_LOAD acqrel (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4434 (bumpState 4433 s)).regs)
      (bumpState 769 (bumpState 4434 (bumpState 4433 s)))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm
  have hld_op : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, hld_op]
  refine baseProg_run Rn _ _ _ hmt fun addr t' hreg => ?_
  have hpre' : bigEndPre t'.regs := by
    rw [hreg]; exact ⟨hmt.el0, hmt.nRW, hmt.noAArch32Above, hmt.aa64el0⟩
  simp only [bind_assoc, run_call, Call.run, Mem.Call.run]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytesEA]
  split
  · rename_i _ s1 hse
    have hpre1 : bigEndPre s1.regs :=
      bigEndPre_of_cfg (setExcl_bigEndCfg addr _ t' () s1 hse) hpre'
    simp only [hse]
    rcases he with rfl | rfl
    · cases rt_unknown
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, run_call, Call.run,
          Mem.Call.run]
        have h32eq : ((32 : Nat) == 32) = true := rfl
        have hdb8 : Sail.Int.toNatChecked (((32 * 2 : Nat) : Int).ediv 8) = 8 := rfl
        simp only [h32eq, ↓reduceIte, bind_assoc, bind_map_left]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        revert hdb8; generalize Sail.Int.toNatChecked (((32 * 2 : Nat) : Int).ediv 8) = d8
        intro hdb8; subst hdb8
        split
        · rename_i data s2 hmr2
          have hpre2 : bigEndPre s2.regs :=
            bigEndPre_of_readCfg (memRead_readCfg _ _ _ s1 data s2 hmr2) hpre1
          have hacc_t : (accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
              (adDraw (bumpState 4434 (bumpState 4433 s)))
              (bumpState 4434 (bumpState 4433 s)).regs).acctype = .AccessType_GPR := by
            simp [accExLDST0, newAccDescGPR0]
          have hst2 : skipState (regime0Sites (bumpState 739 s2).regs ++ [667])
              (bumpState 739 s2) = bigEndState s2 := by
            rw [skipState_append]; rfl
          simp only [hmr2, hacc_t, bigEndProg, run_bump, run_skip, hst2, run_peek, bigEndState_regs]
          refine (bind_okS (bigEndian_run' .AccessType_GPR (by decide) s2 hpre2)).trans ?_
          have hcast1 : (Sail.BitVec.castWidth
              (Sail.BitVec.extractLsb data
                (Sail.Int.toNatChecked (((32 : Nat) : Int) - 1)) 0) : BitVec 32) =
              Sail.BitVec.extractLsb data 31 0 := rfl
          have hxs : ∀ (r : Int), X_set r
              (Sail.Int.toNatChecked (((32 * 2 : Nat) : Int) - ((32 : Nat) : Int)))
              (Sail.BitVec.castWidth (Sail.BitVec.extractLsb data
                (Sail.Int.toNatChecked (((32 * 2 : Nat) : Int) - 1)) 32)) =
              X_set r 32 (Sail.BitVec.extractLsb data 63 32) := fun _ => rfl
          cases bigEnd0 s2.regs
          · simp (config := { decide := true }) only [Bool.false_eq_true, ↓reduceIte,
              ArmFull.assert, PreSail.assert, pure_bind, bind_assoc, Sail.BitVec.castWidth_eq,
              hcast1, hxs]
            simpa only [exclArBit] using setX32_pair_spe_run acqrel Rt Rt2 _ _ (bigEndState s2)
          · simp (config := { decide := true }) only [↓reduceIte, ArmFull.assert, PreSail.assert,
              pure_bind, bind_assoc, Sail.BitVec.castWidth_eq, hcast1, hxs]
            simpa only [exclArBit] using setX32_pair_spe_run acqrel Rt Rt2 _ _ (bigEndState s2)
        · rename_i e s2 hmr2
          simp only [hmr2]
      · simp (config := { decide := true }) only [↓reduceIte, ArmFull.assert, PreSail.assert,
          pure_bind, bind_assoc]
        refine unknownBitsDirect_run 64 _ _ s1 fun v s2 _ => ?_
        simp only [setX, run_setRegs]
        refine (bind_okS (x_write64_total_spec Rt.toNat v s2 Rt.isLt)).trans ?_
        have h1 : (if Rt.toNat = 31 then s2 else
            let g := s2.regs.gpr.setIfInBounds Rt.toNat v
            { s2 with regs := { s2.regs with gpr := g } }) =
            { s2 with regs := writeX64 Rt v s2.regs } := by
          by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
        rw [h1]
        simpa only [exclArBit] using speExtendedTail_run (exclArBit acqrel) 1#1 0#1 true _
    · cases rt_unknown
      · have h64ne : ((64 : Nat) == 32) = false := rfl
        have h64ne' : (64 = 32) ↔ False := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, h64ne, h64ne', bind_assoc]
        let acc := accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
          (adDraw (bumpState 4434 (bumpState 4433 s))) (bumpState 4434 (bumpState 4433 s)).regs
        have hreads_run : ∀ (u : State),
            (Mem_read (BitVec.addInt addr 0) 8 acc >>= fun w13 =>
              X_set Rt.toNat 64 w13 >>= fun _ =>
              Mem_read (BitVec.addInt addr 8) 8 acc >>= fun w14 =>
              X_set Rt2.toNat 64 w14 >>= fun _ =>
              readReg Register.SPESampleInFlight >>= fun w15 =>
                if w15 = true then SPESampleExtendedLoadStore (exclArBit acqrel) 1#1 0#1 true
                else pure ()) u =
            (Prog.call (fun _ => .mem (.read (BitVec.addInt addr 0) 8 acc)) fun w13 =>
              setX Rt w13
                (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8 acc)) fun w14 =>
                  setX Rt2 w14 (speExtendedTail (exclArBit acqrel) 1#1 0#1 true))).run u := by
          intro u
          simp only [run_call, Call.run, Mem.Call.run]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          split
          · rename_i w13 u1 hr1
            simp only [hr1, setX, run_setRegs]
            refine (bind_okS (x_write64_total_spec Rt.toNat w13 u1 Rt.isLt)).trans ?_
            have h1 : (if Rt.toNat = 31 then u1 else
                let g := u1.regs.gpr.setIfInBounds Rt.toNat w13
                { u1 with regs := { u1.regs with gpr := g } }) =
                { u1 with regs := writeX64 Rt w13 u1.regs } := by
              by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
            rw [h1]
            simp only [run_call, Call.run, Mem.Call.run]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            split
            · rename_i w14 u2 hr2
              simp only [hr2, setX, run_setRegs]
              refine (bind_okS (x_write64_total_spec Rt2.toNat w14 u2 Rt2.isLt)).trans ?_
              have h2 : (if Rt2.toNat = 31 then u2 else
                  let g := u2.regs.gpr.setIfInBounds Rt2.toNat w14
                  { u2 with regs := { u2.regs with gpr := g } }) =
                  { u2 with regs := writeX64 Rt2 w14 u2.regs } := by
                by_cases hz2 : Rt2.toNat = 31 <;> simp [writeX64, hz2]
              rw [h2]
              simpa only [exclArBit] using speExtendedTail_run (exclArBit acqrel) 1#1 0#1 true _
            · rename_i e u2 hr2
              simp only [hr2]
          · rename_i e u1 hr1
            simp only [hr1]
        have hdb16 : (((Sail.Int.toNatChecked (((64 * 2 : Nat) : Int).ediv 8)) : Nat) : Int) =
            16 := rfl
        simp only [hdb16, bind_assoc]
        by_cases hal : (!IsAligned__1 addr 16) = true
        · simp only [hal, ↓reduceIte, bind_assoc]
          rw [run_call]
          simp only [Call.run, Exc.run, bind, EStateM.bind]
          cases hf : AlignmentFault _ s1 with
          | error e u0 => simp only [hf]
          | ok f u0 =>
            simp only [hf]
            cases ha : AArch64_Abort addr f u0 with
            | error e u1 => simp only [ha]
            | ok _ u1 =>
              simp only [ha]
              simpa only [exclArBit, bind, EStateM.bind] using hreads_run u1
        · simp only [hal, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
          simpa only [exclArBit] using hreads_run s1
      · have h64ne' : (64 = 32) ↔ False := by decide
        simp (config := { decide := true }) only [↓reduceIte, h64ne', run_call, Call.run,
          ModelDefect.run, ModelDefect.msg, ArmFull.assert, PreSail.assert, bind_assoc]
        rfl
  · rename_i e s1 hse
    simp only [hse]

theorem exclLoadPairCU_run (bti : Bool) (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (Rn Rs Rt Rt2 : BitVec 5) (msg : String) (s : State) (hm : MemReady s)
    (hb : featureAt s.regs .FEAT_BTI = bti) :
    (((if (Rt.toNat == Rt2.toNat : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_LDPOVERLAP
          ArmFull.assert ((c == Constraint.Constraint_UNKNOWN) ||
            ((c == Constraint.Constraint_UNDEF) || (c == Constraint.Constraint_NOP))) msg
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rt_unknown => do
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_LOAD
        Rn.toNat true elsz false rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31))
        : SailM Unit) s =
      (exclLoadPairCUProg bti acqrel elsz Rn Rt Rt2).run s := by
  unfold exclLoadPairCUProg
  refine cu_overlap_run .Unpredictable_LDPOVERLAP 1197 (Rt.toNat == Rt2.toNat) bti msg _ _ s
    (by simp [ConstrainUnpredictable, C47PickLDPOVERLAP]) hb hm.nRW hm.aa64el0 fun rt_unk t1 ht1 =>
    ?_
  have hb1 : featureAt t1.regs .FEAT_BTI = bti := by rw [ht1]; exact hb
  have hm1 : MemReady t1 := memReady_regs ht1 hm
  exact eod_bind bti _ _ t1 hb1 hm1.nRW hm1.aa64el0
    (exclLoadPair_run acqrel elsz he rt_unk Rn Rs Rt Rt2 t1 hm1)

/-! ## Exclusive Pair Stores (`STXP`, `STLXP`) -/

def exclStorePairTail (acqrel : Bool) (dsz : Nat) (Rs : BitVec 5)
    (acc : AccessDescriptor) (addr : BitVec 64) (d : BitVec dsz) : Prog :=
  .call (fun _ => .mem (.exclusivePass addr (dbytesEA dsz))) fun pass =>
    if pass then
      .call (fun _ => .mem (.write addr (dbytesEA dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
      .choose 2887 (.bits 1) fun status =>
        setX Rs (Sail.BitVec.zeroExtend status 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)
    else
      speSetDataVATail addr
        (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 false))

def exclStorePairProg (acqrel : Bool) (elsz dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt Rt2 : BitVec 5) : Prog :=
  .bump 4433 <| .bump 4434 <|
  accExLDSTProg .MemOp_STORE acqrel (Rn.toNat != 31) fun acc =>
  exclBaseProg Rn rn_unknown fun addr =>
  if rt_unknown then
    .choose 6 (.bits dsz) fun d => exclStorePairTail acqrel dsz Rs acc addr d
  else
    .peek (storeData elsz Rt) fun el1 =>
    .peek (storeData elsz Rt2) fun el2 =>
    bigEndProg fun be =>
      let d : BitVec dsz :=
        if be then Sail.BitVec.castWidth (el1 +++ el2) else Sail.BitVec.castWidth (el2 +++ el1)
      exclStorePairTail acqrel dsz Rs acc addr d

def exclStorePairCUProg (bti : Bool) (acqrel : Bool) (elsz : Nat)
    (Rn Rs Rt Rt2 : BitVec 5) : Prog :=
  cuStep 1193 ((Rs.toNat == Rt.toNat) || (Rs.toNat == Rt2.toNat)) bti fun rt_unk =>
  cuStep 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) bti fun rn_unk =>
    eodW bti (exclStorePairProg acqrel elsz (elsz * 2) rn_unk rt_unk Rn Rs Rt Rt2)

theorem exclStorePair_run (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (rn_unknown rt_unknown : Bool) (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_STORE
      Rn.toNat true elsz rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (exclStorePairProg acqrel elsz (elsz * 2) rn_unknown rt_unknown Rn Rs Rt Rt2).run s := by
  unfold execute_aarch64_instrs_memory_exclusive_pair exclStorePairProg
  simp only [run_bump, accExLDSTProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4433 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4433 s) (bumpState 4434 (bumpState 4433 s)) default
    ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  simp only [bind_assoc]
  have hm1 : MemReady (bumpState 4434 (bumpState 4433 s)) :=
    memReady_regs (by simp [bump_regs]) hm
  refine (bind_okS (createAccDescExLDST_run .MemOp_STORE acqrel (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4434 (bumpState 4433 s)).regs)
      (bumpState 769 (bumpState 4434 (bumpState 4433 s)))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [hst_op, Bool.false_eq_true, ↓reduceIte]
  refine exclBaseProg_run_mr Rn rn_unknown _ _ _ hmt fun addr t' hm' => ?_
  let acc := accExLDST0 .MemOp_STORE acqrel (Rn.toNat != 31)
    (adDraw (bumpState 4434 (bumpState 4433 s))) (bumpState 4434 (bumpState 4433 s)).regs
  have htail : ∀ (d : BitVec (elsz * 2)) (t'' : State),
      ((AArch64_ExclusiveMonitorsPass addr (dbytesEA (elsz * 2)) >>= fun w__7 =>
        (if w__7 then do
            Mem_set addr (dbytesEA (elsz * 2)) acc (Sail.BitVec.castWidth d)
            ExclusiveMonitorsStatus ()
          else do
            let w__9 ← readReg Register.SPESampleInFlight
            if w__9 then do SPESetDataVirtualAddress addr; pure 1#1 else pure 1#1) >>=
        fun status => do
        X_set Rs.toNat 32 (Sail.BitVec.zeroExtend status 32)
        let w__15 ← readReg Register.SPESampleInFlight
        if w__15 then SPESampleExtendedLoadStore (exclArBit acqrel) 1#1 0#1 false else pure ())
          : SailM Unit) t'' =
      (exclStorePairTail acqrel (elsz * 2) Rs acc addr d).run t'' := by
    intro d t''
    have hRs := Rs.isLt
    unfold exclStorePairTail
    simp only [bind_assoc, run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i pass s1 hpass
      simp only [hpass]
      cases pass
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        refine (bind_okS (x := readReg Register.SPESampleInFlight)
          (a := Register.SPESampleInFlight.get s1.regs) (s' := s1) rfl).trans ?_
        simp only [speSetDataVATail, run_test]
        cases h9 : Register.SPESampleInFlight.get s1.regs
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, setX, run_setRegs]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          rw [x_write32_total_spec _ _ _ hRs]
          simp only []
          rw [speExtendedTail_run]
          congr 1
          split <;> rename_i hz <;>
            simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
        · simp only [↓reduceIte, bind_assoc, pure_bind, run_call, Call.run, ProfOp.run]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          cases SPESetDataVirtualAddress addr s1 with
          | ok _ s2 =>
            simp only [setX, run_setRegs]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            rw [x_write32_total_spec _ _ _ hRs]
            simp only []
            rw [speExtendedTail_run]
            congr 1
            split <;> rename_i hz <;>
              simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
          | error e s2 => rfl
      · simp only [↓reduceIte, bind_assoc, run_call, Call.run, Mem.Call.run]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        split
        · rename_i _ s2 hwr
          simp only [hwr, ExclusiveMonitorsStatus, bind_assoc, run_choose, Undef.run]
          rw [bind_okS (occLabel_run 2887 s2)]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          cases hst : undefined_bitvector_at (nextLabel 2887 s2) 1 (bumpState 2887 s2) with
          | ok st s3 =>
            simp only [setX, run_setRegs]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            rw [x_write32_total_spec _ _ _ hRs]
            simp only []
            rw [speExtendedTail_run]
            congr 1
            split <;> rename_i hz <;>
              simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
          | error e s3 => rfl
        · rename_i e s2 hwr
          simp only [hwr]
    · rename_i e s1 hpass
      simp only [hpass]
  cases rt_unknown
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, Sail.BitVec.castWidth_eq]
    have hdiv32 : Int.toNatChecked ((↑(32 * 2) : Int).ediv 2) = 32 := rfl
    have hdiv64 : Int.toNatChecked ((↑(64 * 2) : Int).ediv 2) = 64 := rfl
    rcases he with rfl | rfl <;> (
      refine xReadBits_run _ (by first | exact Or.inl rfl | exact Or.inr rfl) Rt _ _ t' ?_
      refine xReadBits_run _ (by first | exact Or.inl rfl | exact Or.inr rfl) Rt2 _ _ t' ?_
      have hnotnv2 : (acc.acctype == AccessType.AccessType_NV2) = false := by
        simp [acc, accExLDST0, newAccDescGPR0]; decide
      refine bigEndProg_run acc.acctype hnotnv2 _ _ t' hm' ?_
      simp only [pure_bind]
      refine (htail _ (bigEndState t')).trans ?_
      cases bigEnd0 t'.regs <;> rfl)
  · simp only [↓reduceIte, bind_assoc, bind_map_left, Sail.BitVec.castWidth_eq]
    refine unknownBitsDirect_run (elsz * 2) _ _ t' fun d t'' _ => ?_
    simpa only [bind_assoc, dbytesEA, exclArBit, acc] using htail d t''

theorem exclStorePairCU_run (bti : Bool) (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (Rn Rs Rt Rt2 : BitVec 5) (msg1 msg2 : String) (s : State) (hm : MemReady s)
    (hb : featureAt s.regs .FEAT_BTI = bti) :
    (((if ((Rs.toNat == Rt.toNat) || (Rs.toNat == Rt2.toNat) : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_DATAOVERLAP
          ArmFull.assert ((c == Constraint.Constraint_UNKNOWN) ||
            ((c == Constraint.Constraint_UNDEF) || (c == Constraint.Constraint_NOP))) msg1
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rt_unknown =>
      (if ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31) : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_BASEOVERLAP
          ArmFull.assert ((c == Constraint.Constraint_UNKNOWN) ||
            ((c == Constraint.Constraint_UNDEF) || (c == Constraint.Constraint_NOP))) msg2
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rn_unknown => do
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_STORE
        Rn.toNat true elsz rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31))
        : SailM Unit) s =
      (exclStorePairCUProg bti acqrel elsz Rn Rs Rt Rt2).run s := by
  unfold exclStorePairCUProg
  refine cu_overlap_run .Unpredictable_DATAOVERLAP 1193
    ((Rs.toNat == Rt.toNat) || (Rs.toNat == Rt2.toNat)) bti msg1 _ _ s
    (by simp [ConstrainUnpredictable, C47PickDATAOVERLAP]) hb hm.nRW hm.aa64el0 fun rt_unk t1 ht1 =>
    ?_
  have hb1 : featureAt t1.regs .FEAT_BTI = bti := by rw [ht1]; exact hb
  have hm1 : MemReady t1 := memReady_regs ht1 hm
  refine cu_overlap_run .Unpredictable_BASEOVERLAP 1190
    ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) bti msg2 _ _ t1
    (by simp [ConstrainUnpredictable, C47PickBASEOVERLAP]) hb1 hm1.nRW hm1.aa64el0
    fun rn_unk t2 ht2 => ?_
  have hb2 : featureAt t2.regs .FEAT_BTI = bti := by rw [ht2]; exact hb1
  have hm2 : MemReady t2 := memReady_regs ht2 hm1
  exact eod_bind bti _ _ t2 hb2 hm2.nRW hm2.aa64el0
    (exclStorePair_run acqrel elsz he rn_unk rt_unk Rn Rs Rt Rt2 t2 hm2)

end IsaWitness.ModelIface.Decode.FormsStep.LoadStorePairEAKit
