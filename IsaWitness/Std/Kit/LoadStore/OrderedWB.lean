/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.OrderedWB.Defs
import all IsaWitness.Std.Kit.LoadStore.OrderedWB.Defs
public import IsaWitness.Std.Kit.LoadStore.Ordered
public import IsaWitness.Std.Kit.Memory.Internal.AtomicReads
public import IsaWitness.Std.Kit.LoadStore.WbDecode

@[expose] public section

/-!
# LOAD/STORE kit: Ordered / RCpc Writeback (`LDAPR_writeback`, `STLR_writeback`)

Provides:
* `rcpcLoadWBProg` / `rcpcLoadWBProg_reads` / `rcpcLoadWB_run`: `execute_aarch64_instrs_memory_ordered_rcpc`
  with symbolic `wback` / `wb_unknown` and `offset`.
* `orderedStoreWBProg` / `orderedStoreWBProg_reads` / `orderedStoreWB_run`: `execute_aarch64_instrs_memory_ordered`
  for `MemOp_STORE`, `limitedordered = false`, `wback = true`, symbolic `rt_unknown` and negative `offset`.
* `wbOverlapLD_reads_ar` / `wbOverlapST_reads_ar` / `wbDecodeLD2_run`: `EodCases`-ready overlap decode wrappers
  over `AtomicReads.ldstReads`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.EodCases IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.OrderedWB
noncomputable section

private theorem setSP_reads_ar (v : BitVec 64) {k : Prog} (hk : k.Reads AtomicReads.ldstReads) :
    (setSP v k).Reads AtomicReads.ldstReads :=
  .setRegs (fun _ _ r r' _ _ l hl => by
    simp only [spFp, List.mem_singleton] at hl; subst hl
    simp [Loc.copy, Register.SP_EL0]) hk

private theorem setBase_reads_ar (Rn : BitVec 5) (v : BitVec 64) {k : Prog} (hk : k.Reads AtomicReads.ldstReads) :
    (setBase Rn v k).Reads AtomicReads.ldstReads := by
  unfold setBase
  split
  · exact setSP_reads_ar v hk
  · exact AtomicReads.setX_reads Rn v hk

theorem wbOverlapLD_reads_ar (b overlap : Bool) {k : Bool → Bool → Prog}
    (hk : ∀ wb wbU, (k wb wbU).Reads AtomicReads.ldstReads) :
    (wbOverlapLD b overlap k).Reads AtomicReads.ldstReads := by
  have e : ∀ {p : Prog}, p.Reads AtomicReads.ldstReads → (EodCases.eodW b p).Reads AtomicReads.ldstReads :=
    fun hp => EodCases.eodW_reads btiReads_sub_ldstReads b hp
  unfold wbOverlapLD
  split
  · refine .choose fun v => ?_
    split
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (hk _ _)
    · exact e (hk _ _)
  · exact e (hk _ _)

theorem wbOverlapST_reads_ar (b overlap : Bool) {k : Bool → Prog}
    (hk : ∀ rtU, (k rtU).Reads AtomicReads.ldstReads) :
    (wbOverlapST b overlap k).Reads AtomicReads.ldstReads := by
  have e : ∀ {p : Prog}, p.Reads AtomicReads.ldstReads → (EodCases.eodW b p).Reads AtomicReads.ldstReads :=
    fun hp => EodCases.eodW_reads btiReads_sub_ldstReads b hp
  unfold wbOverlapST
  split
  · refine .choose fun v => ?_
    split
    · exact e (hk _)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (hk _)
  · exact e (hk _)

theorem rcpcWbTail_reads (Rn : BitVec 5) (wb wbU : Bool) (newAddr : BitVec 64) :
    (rcpcWbTail Rn wb wbU newAddr).Reads AtomicReads.ldstReads := by
  unfold rcpcWbTail
  cases wb
  · exact speExtendedTail_reads _ _ _ _
  cases wbU
  · exact setBase_reads_ar Rn _ (speExtendedTail_reads _ _ _ _)
  · exact .choose fun _ => setBase_reads_ar Rn _ (speExtendedTail_reads _ _ _ _)

theorem rcpcLoadWBProg_reads (dsz regsize offset : Nat) (Rn Rt : BitVec 5) (wb wbU : Bool) :
    (rcpcLoadWBProg dsz regsize offset Rn Rt wb wbU).Reads AtomicReads.ldstReads :=
  .bump <|
  accLDAcqPCProg_reads true fun _ =>
  AtomicReads.baseProg_reads Rn fun addr =>
  .call (fun _ _ _ => rfl) fun _ =>
    AtomicReads.setX_reads Rt _ (rcpcWbTail_reads Rn wb wbU (BitVec.addInt addr offset))

private theorem rcpcWbTail_run (Rn : BitVec 5) (wb wbU : Bool) (newAddr : BitVec 64) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) :
    ((if wb = true then
        ((if wbU = true then __UNKNOWN_bits 64 else pure newAddr) >>= fun x =>
          (if (Rn.toNat == 31) = true then SP_set x else X_set (Rn.toNat : Int) 64 x) >>= fun _ =>
            readReg Register.SPESampleInFlight >>= fun w__3 =>
              if w__3 = true then SPESampleExtendedLoadStore 1#1 0#1 0#1 true else pure ())
      else
        (readReg Register.SPESampleInFlight >>= fun w__3 =>
          if w__3 = true then SPESampleExtendedLoadStore 1#1 0#1 0#1 true else pure ())) : SailM Unit) s =
      (rcpcWbTail Rn wb wbU newAddr).run s := by
  unfold rcpcWbTail setBase
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speExtendedTail_run 1#1 0#1 0#1 true s
  simp only [↓reduceIte, bind_assoc]
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte]
    cases wbU
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact setSP_run newAddr _ _ s el0 fun t => speExtendedTail_run 1#1 0#1 0#1 true t
    · simp only [↓reduceIte]
      exact unknown_run 64 _ _ s fun v => setSP_run _ _ _ _ el0 fun t => speExtendedTail_run 1#1 0#1 0#1 true t
  · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
    simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
    cases wbU
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact setX_run Rn hn newAddr _ _ s fun t => speExtendedTail_run 1#1 0#1 0#1 true t
    · simp only [↓reduceIte]
      exact unknown_run 64 _ _ s fun v => setX_run Rn hn _ _ _ _ fun t => speExtendedTail_run 1#1 0#1 0#1 true t

theorem rcpcLoadWB_run (dsz regsize offset : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
    (Rn Rt : BitVec 5) (wb wbU : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered_rcpc dsz Rn.toNat offset regsize Rt.toNat true wbU wb s =
      (rcpcLoadWBProg dsz regsize offset Rn Rt wb wbU).run s := by
  unfold execute_aarch64_instrs_memory_ordered_rcpc rcpcLoadWBProg
  simp only [Prog.run_bump, accLDAcqPCProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4397 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4397 s) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescLDAcqPC_run true (bumpState 4397 s)
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4397 s).regs) (bumpState 769 (bumpState 4397 s))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm1
  refine baseProg_run Rn _ _ _ hmt fun addr t' hreg => ?_
  have hel0 : t'.regs.PSTATE.EL = 0#2 := by rw [hreg]; exact hmt.el0
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    simp only [bind_assoc, bind_map_left, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind, OrderedWB.dbytes]
    split
    · rename_i v s' hres
      have hel0' : s'.regs.PSTATE.EL = 0#2 := read_ok_el0 hres hel0
      simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, loadVal, ↓reduceIte,
        Bool.false_eq_true, reduceCtorEq]
      refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
      · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      first
        | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRt]
        | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRt]
      simp only []
      rw [rcpcWbTail_run Rn wb wbU (BitVec.addInt addr offset) _ (by split <;> exact hel0')]
      congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
    · rename_i e s' hres
      simp only [hres])

/-- 2-tuple variant of `WbDecode.wbDecodeLD_run` matching `decode_ldapr_..._writeback`. -/
theorem wbDecodeLD2_run (b overlap : Bool) (msg : String) (m : Bool → Bool → SailM Unit) (k : Bool → Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ wb wbU (u : State), u.regs = t.regs → m wb wbU u = (k wb wbU).run u) :
    (((if overlap = true then do
          let c ← ConstrainUnpredictable .Unpredictable_WBOVERLAPLD
          ArmFull.assert ((BEq.beq c Constraint.Constraint_WBSUPPRESS) || ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
            ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
          match c with
          | .Constraint_WBSUPPRESS => pure (false, false)
          | .Constraint_UNKNOWN => pure (true, true)
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure (false, true)
          | _ => pure (false, true)
        else pure (false, true)) >>= fun __x => do
      __ArmCertEndOfDecode ()
      m __x.snd __x.fst) : SailM Unit) t = (wbOverlapLD b overlap k).run t := by
  unfold wbOverlapLD
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact EodCases.eod_bind b _ _ t hb nrw aa64 (hmk _ _ t rfl)
  obtain ⟨v, hcu, hch⟩ := wbld_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1208 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLD, beq_self_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact nop_run b (bumpState 1208 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ _ hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind,
        bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_eq_true] at h0 h1 h2 ⊢
      exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ _ hr)

theorem orderedStoreWBProg_reads (dsz : Nat) (offset : Int) (Rn Rt : BitVec 5) (rtU : Bool) :
    (orderedStoreWBProg dsz offset Rn Rt rtU).Reads AtomicReads.ldstReads :=
  .bump <| .bump <| .bump <|
  accAcqRelProg_reads .MemOp_STORE true fun _ =>
  AtomicReads.baseProg_reads Rn fun base => by
    cases rtU
    · exact .peek (fun _ _ h => AtomicReads.storeData_agree dsz Rt h) fun _ =>
        .call (fun _ _ _ => rfl) fun _ =>
          setBase_reads_ar Rn _ (speExtendedTail_reads _ _ _ _)
    · exact .choose fun _ =>
        .call (fun _ _ _ => rfl) fun _ =>
          setBase_reads_ar Rn _ (speExtendedTail_reads _ _ _ _)

theorem orderedStoreWB_run (dsz regsize : Nat) (offset : Int)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (Rn Rt : BitVec 5) (rtU : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered dsz false .MemOp_STORE Rn.toNat offset regsize rtU Rt.toNat true true s =
      (orderedStoreWBProg dsz offset Rn Rt rtU).run s := by
  unfold execute_aarch64_instrs_memory_ordered orderedStoreWBProg
  simp only [Prog.run_bump, accAcqRelProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4430 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4430 s) (bumpState 4431 (bumpState 4430 s)) default
    (by exact ⟨_, rfl⟩) (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4431 (bumpState 4430 s))
    (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) :=
    memReady_of_regs_eq (by simp [bump_regs]) hm
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (bind_okS (createAccDescAcqRel_run .MemOp_STORE true _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4432 (bumpState 4431 (bumpState 4430 s))).regs)
      (bumpState 769 (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm1
  refine baseProg_run Rn _ _ _ hmt fun base t' hreg => ?_
  have hel0 : t'.regs.PSTATE.EL = 0#2 := by rw [hreg]; exact hmt.el0
  let addr := BitVec.addInt base offset
  have hst_ld : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  have htail : ∀ (d : BitVec dsz) (t'' : State), t''.regs.PSTATE.EL = 0#2 →
      ((Mem_set addr (OrderedWB.dbytes dsz)
          (accAcqRel0 .MemOp_STORE true (adDraw (bumpState 4432 (bumpState 4431 (bumpState 4430 s)))) (bumpState 4432 (bumpState 4431 (bumpState 4430 s))).regs)
          (Sail.BitVec.castWidth d) >>= fun _ =>
        (if (Rn.toNat == 31) = true then SP_set addr else X_set (Rn.toNat : Int) 64 addr) >>= fun _ =>
          readReg Register.SPESampleInFlight >>= fun w__6 =>
            if w__6 = true then SPESampleExtendedLoadStore 1#1 0#1 0#1 false else pure ()) : SailM Unit) t'' =
      (Prog.call (fun _ => .mem (.write addr (OrderedWB.dbytes dsz)
        (accAcqRel0 .MemOp_STORE true (adDraw (bumpState 4432 (bumpState 4431 (bumpState 4430 s)))) (bumpState 4432 (bumpState 4431 (bumpState 4430 s))).regs)
        (Sail.BitVec.castWidth d))) fun _ =>
        setBase Rn addr (speExtendedTail 1#1 0#1 0#1 false)).run t'' := by
    intro d t'' hel
    simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind, OrderedWB.dbytes]
    split
    · rename_i _ s' hres
      have hel' : s'.regs.PSTATE.EL = 0#2 := store_ok_el0 _ _ _ _ _ _ hres hel
      simp only [hres]
      unfold setBase
      by_cases hn : Rn.toNat = 31
      · simp only [hn, beq_self_eq_true, ↓reduceIte]
        exact setSP_run addr _ _ s' hel' fun u => speExtendedTail_run 1#1 0#1 0#1 false u
      · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
        simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
        exact setX_run Rn hn addr _ _ s' fun u => speExtendedTail_run 1#1 0#1 0#1 false u
    · rename_i e s' hres
      simp only [hres]
  cases rtU
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
    have hRt := Rt.isLt
    rcases hd with rfl | rfl | rfl | rfl <;> (
      simp only [bind_map_left, Prog.run_peek]
      first
        | refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ hRt)).trans ?_
      simpa (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq,
        AArch64_SetLSInstructionSyndrome, OrderedWB.dbytes, addr, hst_ld] using htail (storeData _ Rt t'.regs) t' hel0)
  · rcases hd with rfl | rfl | rfl | rfl <;> (
      simp only [↓reduceIte, bind_assoc, bind_map_left]
      refine unknown_run _ _ _ t' fun v => ?_
      simpa only [AArch64_SetLSInstructionSyndrome, OrderedWB.dbytes, addr, hst_ld, Sail.BitVec.castWidth_eq] using
        htail (Sail.BitVec.castWidth v) (bumpState 6 t') hel0)


end
end IsaWitness.Std.LdstKit.OrderedWB
