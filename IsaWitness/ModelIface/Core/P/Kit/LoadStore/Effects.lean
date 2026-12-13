/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects

public section

/-! # LOAD/STORE kit: effects

The `FormEffects` facts of the kit's programs: they write the general registers, `SP_EL0`
(writeback) and the SPE
sample; call the memory read and write and the SP alignment fault (and, with FEAT_BTI, the
branch-target exception);
draw at the access-descriptor site (769), the UNKNOWN site (6) and the writeback-overlap sites
(1208, 1209). The
execute programs never `raise`; the decode's overlap choice does (UNDEF, NOP). `EodEffects.effects`
is the
`FormEffects` of an `EodCases` specification. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.Std.Mem
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem bump_fx {site : Nat} {k : Prog} (h : Fx k) : Fx (.bump site k) := ⟨.bump h.w, .bump h.c,
    .bump h.k⟩

theorem peek_fx {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Fx (k v)) : Fx (.peek f k) :=
  ⟨.peek fun _ => (h _).w, .peek fun _ => (h _).c, .peek fun _ => (h _).k⟩

theorem choose_fx {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} (hs : site ∈ ldstChoices)
    (h : ∀ v, Fx (k v)) : Fx (.choose site u k) :=
  ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose hs fun _ => (h _).k⟩

theorem accGPRProg_fx (memop : MemOp) (nt priv tc : Bool) {k : AccessDescriptor → Prog} (hk : ∀ D,
    Fx (k D)) :
    Fx (accGPRProg memop nt priv tc k) :=
  ⟨.choose fun _ => .skip (.peek fun _ => (hk _).w), .choose fun _ =>
      .skip (.peek fun _ => (hk _).c),
    .choose (by simp [ldstChoices]) fun _ => .skip (.peek fun _ => (hk _).k)⟩

theorem accGPRProg_noRaise (memop : MemOp) (nt priv tc : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ D, (k D).NoRaise) : (accGPRProg memop nt priv tc k).NoRaise :=
  .choose fun _ => .skip (.peek fun _ => hk _)

theorem spCheckProg_fx {k : Prog} (hk : Fx k) : Fx (spCheckProg k) :=
  ⟨.bump <| .skip <| .test (.call fun _ => hk.w) hk.w,
    .bump <| .skip <| .test (.call (fun _ => by simp [Call.kind, Exc.kind, ldstCalls]) fun _ =>
        hk.c) hk.c,
    .bump <| .skip <| .test (.call fun _ => hk.k) hk.k⟩

theorem spCheckProg_noRaise {k : Prog} (hk : k.NoRaise) : (spCheckProg k).NoRaise :=
  .bump <| .skip <| .test (.call fun _ => hk) hk

theorem baseProg_fx (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, Fx (k v)) : Fx (baseProg Rn k)
    := by
  unfold baseProg
  split
  · exact spCheckProg_fx ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩
  · exact ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩

theorem baseProg_noRaise (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, (k v).NoRaise) :
    (baseProg Rn k).NoRaise := by
  unfold baseProg
  split
  · exact spCheckProg_noRaise (.peek hk)
  · exact .peek hk

theorem setX_fx (d : BitVec 5) (v : BitVec 64) {k : Prog} (hk : Fx k) : Fx (setX d v k) := by
  refine ⟨.setRegs (fun l hl => ?_) hk.w, .setRegs hk.c, .setRegs hk.k⟩
  unfold xFp at hl
  split at hl
  · simp only [List.mem_singleton] at hl
    subst hl
    simp [ldstWrites, gpr_mem_allGprs]
  · simp at hl

theorem setSP_fx (v : BitVec 64) {k : Prog} (hk : Fx k) : Fx (setSP v k) :=
  ⟨.setRegs (fun l hl => by simp [ldstWrites, hl]) hk.w, .setRegs hk.c, .setRegs hk.k⟩

theorem setBase_fx (Rn : BitVec 5) (v : BitVec 64) {k : Prog} (hk : Fx k) : Fx (setBase Rn v k) :=
    by
  unfold setBase
  split
  · exact setSP_fx v hk
  · exact setX_fx Rn v hk

theorem speTail_fx : Fx speTail :=
  ⟨.test (.setRegs (fun l hl => by simp [ldstWrites, hl]) .done) .done, .test (.setRegs .done)
      .done,
    .test (.setRegs .done) .done⟩

theorem speTail_noRaise : speTail.NoRaise := .test (.setRegs .done) .done

theorem setX_noRaise (d : BitVec 5) (v : BitVec 64) {k : Prog} (hk : k.NoRaise) : (setX d v
    k).NoRaise := .setRegs hk

theorem setBase_noRaise (Rn : BitVec 5) (v : BitVec 64) {k : Prog} (hk : k.NoRaise) :
    (setBase Rn v k).NoRaise := by
  unfold setBase
  split
  · exact .setRegs hk
  · exact .setRegs hk

theorem wbTail_fx (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : Fx (wbTail Rn wb wbU a) := by
  unfold wbTail
  split
  · split
    · have h := fun v => setBase_fx Rn v speTail_fx
      exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [ldstChoices]) fun
          _ => (h _).k⟩
    · exact setBase_fx Rn a speTail_fx
  · exact speTail_fx

theorem wbTail_noRaise (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : (wbTail Rn wb wbU
    a).NoRaise := by
  unfold wbTail
  split
  · split
    · exact .choose fun _ => setBase_noRaise Rn _ speTail_noRaise
    · exact setBase_noRaise Rn a speTail_noRaise
  · exact speTail_noRaise

theorem readCall_fx (a : BitVec 64) (n : Nat) (acc : AccessDescriptor) {k : BitVec (n * 8) → Prog}
    (hk : ∀ d, Fx (k d)) :
    Fx (.call (fun _ => .mem (.read a n acc)) k) :=
  ⟨.call fun _ => (hk _).w, .call (fun _ => by simp [Call.kind, Mem.Call.kind, ldstCalls]) fun _ =>
      (hk _).c,
    .call fun _ => (hk _).k⟩

theorem writeCall_fx (a : BitVec 64) (n : Nat) (acc : AccessDescriptor) (d : BitVec (n * 8)) {k :
    Unit → Prog}
    (hk : ∀ u, Fx (k u)) : Fx (.call (fun _ => .mem (.write a n acc d)) k) :=
  ⟨.call fun _ => (hk _).w, .call (fun _ => by simp [Call.kind, Mem.Call.kind, ldstCalls]) fun _ =>
      (hk _).c,
    .call fun _ => (hk _).k⟩

theorem loadUProg_fx (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    Fx (loadUProg dsz regsize signed Rn Rt offset) := by
  unfold loadUProg
  exact bump_fx <| bump_fx <| accGPRProg_fx _ _ _ _ fun _ => baseProg_fx Rn fun _ =>
    readCall_fx _ _ _ fun _ => setX_fx Rt _ speTail_fx

theorem loadUProg_noRaise (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec
    64) :
    (loadUProg dsz regsize signed Rn Rt offset).NoRaise :=
  .bump <| .bump <| accGPRProg_noRaise _ _ _ _ fun _ => baseProg_noRaise Rn fun _ =>
    .call fun _ => setX_noRaise _ _ speTail_noRaise

theorem storeUProg_fx (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) : Fx (storeUProg dsz Rn Rt
    offset) := by
  unfold storeUProg
  exact bump_fx <| bump_fx <| accGPRProg_fx _ _ _ _ fun _ => baseProg_fx Rn fun _ =>
    peek_fx fun _ => writeCall_fx _ _ _ _ fun _ => speTail_fx

theorem storeUProg_noRaise (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    (storeUProg dsz Rn Rt offset).NoRaise :=
  .bump <| .bump <| accGPRProg_noRaise _ _ _ _ fun _ => baseProg_noRaise Rn fun _ =>
    .peek fun _ => .call fun _ => speTail_noRaise

theorem loadProg_fx (l1 l2 : Nat) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset :
    BitVec 64)
    (post wb wbU tc : Bool) : Fx (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc) :=
        by
  unfold loadProg
  exact bump_fx <| bump_fx <| accGPRProg_fx _ _ _ _ fun _ => baseProg_fx Rn fun _ =>
    readCall_fx _ _ _ fun _ => setX_fx Rt _ (wbTail_fx _ _ _ _)

theorem loadProg_noRaise (l1 l2 : Nat) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64)
    (post wb wbU tc : Bool) : (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU
        tc).NoRaise :=
  .bump <| .bump <| accGPRProg_noRaise _ _ _ _ fun _ => baseProg_noRaise Rn fun _ =>
    .call fun _ => setX_noRaise _ _ (wbTail_noRaise _ _ _ _)

theorem storeDataProg_fx (dsz : Nat) (Rt : BitVec 5) (rtU : Bool) {k : BitVec dsz → Prog} (hk : ∀ d,
    Fx (k d)) :
    Fx (storeDataProg dsz Rt rtU k) := by
  unfold storeDataProg
  split
  · exact ⟨.choose fun _ => (hk _).w, .choose fun _ => (hk _).c, .choose (by simp [ldstChoices]) fun
      _ => (hk _).k⟩
  · exact ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩

theorem storeProg_fx (l1 l2 : Nat) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU
    rtU tc : Bool) :
    Fx (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc) := by
  unfold storeProg
  exact bump_fx <| bump_fx <| accGPRProg_fx _ _ _ _ fun _ => baseProg_fx Rn fun _ =>
    storeDataProg_fx dsz Rt rtU fun _ => writeCall_fx _ _ _ _ fun _ => wbTail_fx _ _ _ _

theorem storeProg_noRaise (l1 l2 : Nat) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb
    wbU rtU tc : Bool) :
    (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc).NoRaise := by
  refine .bump <| .bump <| accGPRProg_noRaise _ _ _ _ fun _ => baseProg_noRaise Rn fun _ => ?_
  unfold storeDataProg
  split
  · exact .choose fun _ => .call fun _ => wbTail_noRaise _ _ _ _
  · exact .peek fun _ => .call fun _ => wbTail_noRaise _ _ _ _

/-! ## The decode's overlap choice -/

theorem eodW_fx (b : Bool) {k : Prog} (hk : Fx k) : Fx (EodCases.eodW b k) := by
  unfold EodCases.eodW EodCases.bteCall
  split
  · exact ⟨.test (.call fun _ => hk.w) hk.w,
      .test (.call (fun _ => by simp [Call.kind, Exc.kind, ldstCalls]) fun _ => hk.c) hk.c,
      .test (.call fun _ => hk.k) hk.k⟩
  · exact hk

theorem raise_fx (e : State → exception) : Fx (.raise e) := ⟨.raise, .raise, .raise⟩

theorem wbOverlapLD_fx (b overlap : Bool) {k : Bool → Bool → Prog} (hk : ∀ wb wbU, Fx (k wb wbU)) :
    Fx (wbOverlapLD b overlap k) := by
  unfold wbOverlapLD
  split
  · have h : ∀ v : Int, Fx (match Sail.Int.toNatChecked v with
        | 0 => EodCases.eodW b nopProg
        | 1 => EodCases.eodW b undefProg
        | 2 => EodCases.eodW b (k true true)
        | _ => EodCases.eodW b (k false false)) := by
      intro v
      split
      · exact eodW_fx b (raise_fx _)
      · exact eodW_fx b (raise_fx _)
      · exact eodW_fx b (hk _ _)
      · exact eodW_fx b (hk _ _)
    exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [ldstChoices]) fun
        _ => (h _).k⟩
  · exact eodW_fx b (hk _ _)

theorem wbOverlapST_fx (b overlap : Bool) {k : Bool → Prog} (hk : ∀ rtU, Fx (k rtU)) :
    Fx (wbOverlapST b overlap k) := by
  unfold wbOverlapST
  split
  · have h : ∀ v : Int, Fx (match Sail.Int.toNatChecked v with
        | 0 => EodCases.eodW b (k false)
        | 1 => EodCases.eodW b nopProg
        | 2 => EodCases.eodW b undefProg
        | _ => EodCases.eodW b (k true)) := by
      intro v
      split
      · exact eodW_fx b (hk _)
      · exact eodW_fx b (raise_fx _)
      · exact eodW_fx b (raise_fx _)
      · exact eodW_fx b (hk _)
    exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [ldstChoices]) fun
        _ => (h _).k⟩
  · exact eodW_fx b (hk _)

end

/-! ## Effects of `EodCases` specifications -/

namespace EodEffects

variable {F : Type}

end EodEffects

end IsaWitness.Std.LdstKit
