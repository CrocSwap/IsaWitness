/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.LdstSegments
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnprivKit

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

abbrev EodDecodeEq {F : Type} (form : Form) (encode : F → BitVec 32)
    (D : Bool → F → Prog) (occs : List Nat) : Prop :=
  ∀ (b : Bool) (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    UserReady form s → featureAt s.regs .FEAT_BTI = b →
    (__DecodeA64 (real := real) pc (encode x)) s =
      (BtiStep.decodePrefix form.seeIndex occs (D b x)).run s

theorem natCast_bne31 (n : BitVec 5) : (((n.toNat : Int) != 31) = (n.toNat != 31)) := by
  have h : ((n.toNat : Int) == (31 : Int)) = (n.toNat == 31) := by
    by_cases he : n.toNat = 31
    · rw [he]; rfl
    · have hi : (n.toNat : Int) ≠ 31 := by omega
      simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hi]
  simp only [bne, h]

theorem natCast_beq (a b : Nat) : (((a : Int) == (b : Int)) = (a == b)) := by
  by_cases he : a = b
  · rw [he]; simp
  · have hi : (a : Int) ≠ (b : Int) := by omega
    simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hi]

theorem shiftl8 (x : BitVec 9) :
    Sail.BitVec.signExtend (w' := 64) x = sign_extend x 64 := rfl

theorem uao_run (s : State) : HaveUAOExt () s = .ok (featureAt s.regs .FEAT_UAO) s := by
  unfold HaveUAOExt
  exact feature_run .FEAT_UAO s

theorem unprivPriv_run (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    AArch64_IsUnprivAccessPriv () s = .ok false (bumpState 1676 s) := by
  unfold AArch64_IsUnprivAccessPriv
  obtain ⟨v, hv⟩ : ∃ v, undefined_bool_at (nextLabel 1676 s) () (bumpState 1676 s) =
      .ok v (bumpState 1676 s) := ⟨_, rfl⟩
  simp only [bind_assoc]
  rw [bind_okS (occLabel_run 1676 s), bind_okS hv]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 1676 s) rfl).trans ?_
  have he : (s.regs.PSTATE.EL == EL0) = true := by simp [el0, EL0]
  simp only [he, ↓reduceIte, pure_bind]
  refine (bind_okS (uao_run _)).trans ?_
  cases featureAt (bumpState 1676 s).regs .FEAT_UAO
  · rfl
  · simp only [↓reduceIte, bind_assoc]
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
      (s' := bumpState 1676 s) rfl).trans ?_
    rw [pure_bind]
    by_cases h : (s.regs.PSTATE.UAO == 1#1) = true
    · simp only [h, ↓reduceIte]
      refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
        (s' := bumpState 1676 s) rfl).trans ?_
      simp [el0, EL0, pure, EStateM.pure]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      rfl

def wbOverlapLD (b overlap : Bool) (k : Bool → Bool → Prog) : Prog :=
  if overlap then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | 2 => EodCases.eodW b (k true true)
      | _ => EodCases.eodW b (k false false)
  else EodCases.eodW b (k true false)

def wbDecodeLD (c0 : Constraint) (overlap : Bool) (msg : String)
    (m : Bool → Bool → SailM Unit) : SailM Unit := do
  let c ← if overlap then ConstrainUnpredictable .Unpredictable_WBOVERLAPLD else pure c0
  if overlap then
    match c with
    | .Constraint_WBSUPPRESS => do __ArmCertEndOfDecode (); m false false
    | .Constraint_UNKNOWN => do __ArmCertEndOfDecode (); m true true
    | .Constraint_UNDEF => do __ArmCertEndOfDecode (); AArch64_UndefinedFault ()
    | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction ()
    | _ => do ArmFull.assert false msg; __ArmCertEndOfDecode (); m true false
  else do __ArmCertEndOfDecode (); m true false

def wbDecodeST (overlap : Bool) (msg : String) (m : Bool → SailM Unit) : SailM Unit := do
  if overlap then
    let c ← ConstrainUnpredictable .Unpredictable_WBOVERLAPST
    match c with
    | .Constraint_NONE => do __ArmCertEndOfDecode (); m false
    | .Constraint_UNKNOWN => do __ArmCertEndOfDecode (); m true
    | .Constraint_UNDEF => do __ArmCertEndOfDecode (); AArch64_UndefinedFault ()
    | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction ()
    | _ => do ArmFull.assert false msg; __ArmCertEndOfDecode (); m false
  else do __ArmCertEndOfDecode (); m false

theorem wbDecodeLD_run_noOverlap (c0 : Constraint) (b : Bool) (msg : String)
    (m : Bool → Bool → SailM Unit) (k : Bool → Bool → Prog) (t : State)
    (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ wb wbU (u : State), u.regs = t.regs → m wb wbU u = (k wb wbU).run u) :
    wbDecodeLD c0 false msg m t = (wbOverlapLD b false k).run t := by
  unfold wbDecodeLD wbOverlapLD
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  exact eod_bind b _ _ t hb nrw aa64 (hmk _ _ t rfl)

theorem wbDecodeST_run_noOverlap (b : Bool) (msg : String)
    (m : Bool → SailM Unit) (k : Bool → Prog) (t : State)
    (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ (u : State), u.regs = t.regs → m false u = (k false).run u) :
    wbDecodeST false msg m t = (wbOverlapST b false k).run t := by
  unfold wbDecodeST wbOverlapST
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  exact eod_bind b _ _ t hb nrw aa64 (hmk t rfl)

set_option hygiene false in
macro "ldst_loadw_close" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    bind_map_left, run_call, Std.Call.run, Mem.Call.run, rd64]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytes]
  split
  · rename_i v s' hres
    simp (config := { decide := true }) only [hres, setX, run_setRegs, loadVal, ↓reduceIte,
      Bool.false_eq_true, reduceCtorEq, wbTail]
    refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
    · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    first
      | rw [x_write64_total_spec _ _ _ $h]
      | rw [x_write32_total_spec _ _ _ $h]
    simp only []
    rw [speTail_run]
    congr 1
    split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
      <;> rfl
  · rename_i e s' hres
    simp only [hres]))

set_option hygiene false in
macro "ldst_storew_after_f" hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq,
    dbytes, run_call, Std.Call.run, Mem.Call.run, bind_assoc, wbTail]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    simp only [hres]
    exact speTail_run _
  · rename_i e s' hres
    simp only [hres]))

set_option hygiene false in
macro "ldst_storew_close" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, bind_assoc, bind_map_left, run_peek, rd64, reduceCtorEq, storeDataProg]
  first
    | (refine (bind_okS (x_read8_total_spec _ _ $h)).trans ?_; ldst_storew_after_f $hn, $hel)
    | (refine (bind_okS (x_read16_total_spec _ _ $h)).trans ?_; ldst_storew_after_f $hn, $hel)
    | (refine (bind_okS (x_read32_total_spec _ _ $h)).trans ?_; ldst_storew_after_f $hn, $hel)
    | (refine (bind_okS (x_read64_total_spec _ _ $h)).trans ?_; ldst_storew_after_f $hn, $hel)))

theorem loadUP_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
      dsz .MemOp_LOAD Rn.toNat false offset false regsize false signed Rt.toNat tc false false s =
      (Prog.bump 4583 (loadProg 4584 1676 dsz regsize signed Rn Rt offset false false false tc)).run
        s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
  simp only [loadProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4583 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4584 (bumpState 4583 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (unprivPriv_run (bumpState 4584 (bumpState 4583 s)) hm.el0)).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false false tc
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s)))
    hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  generalize Mem.accGPR0 MemOp.MemOp_LOAD false false tc
    (Mem.adDraw (bumpState 1676 (bumpState 4584 (bumpState 4583 s))))
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs = acc
  generalize ht : skipState (Mem.accSites (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs)
    (bumpState 769 (bumpState 1676 (bumpState 4584 (bumpState 4583 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;>
    cases signed <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
        (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [run_peek]
      refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      ldst_loadw_close hRt, hn, (by rw [hr]; exact hm.el0)
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [run_peek]
      refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      ldst_loadw_close hRt, hn, (by rw [hrt]; exact hm.el0)

theorem storeUP_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (regsize : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
      dsz .MemOp_STORE Rn.toNat false offset false regsize false false Rt.toNat tc false false s =
      (Prog.bump 4583 (storeProg 4584 1676 dsz Rn Rt offset false false false false tc)).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
  simp only [storeProg, run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4583 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4584 (bumpState 4583 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (unprivPriv_run (bumpState 4584 (bumpState 4583 s)) hm.el0)).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false false tc
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s)))
    hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  generalize Mem.accGPR0 MemOp.MemOp_STORE false false tc
    (Mem.adDraw (bumpState 1676 (bumpState 4584 (bumpState 4583 s))))
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs = acc
  generalize ht : skipState (Mem.accSites (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs)
    (bumpState 769 (bumpState 1676 (bumpState 4584 (bumpState 4583 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0)
        (by rw [hrt]; exact hm.noAArch32Above) (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [run_peek]
      refine (bind_okS (sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      have hel : (spCheckState t).regs.PSTATE.EL = 0#2 := by rw [hr]; exact hm.el0
      ldst_storew_close hRt, hn, hel
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [run_peek]
      refine (bind_okS (x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      have hel : t.regs.PSTATE.EL = 0#2 := by rw [hrt]; exact hm.el0
      ldst_storew_close hRt, hn, hel

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreUnprivKit
