/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ldra.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ldra.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects

@[expose] public noncomputable section

/-! # LOAD/STORE kit: pointer-authenticated loads (LDRAA, LDRAB; FEAT_PAuth)

`execute_aarch64_instrs_memory_single_general_immediate_signed_pac`: the address draw (site 4580,
unused), the
access descriptor, the execute's own writeback-overlap choice (`Unpredictable_WBOVERLAPLD`, site
1208, when
`wback ∧ n = t ∧ n ≠ 31`), the base (`SP` or `X[n]`), the data-address authentication
`AuthDA`/`AuthDB` with
modifier `X[31] = 0` (the typed `.pac` call), the SP alignment check (after the authentication), the
8-byte read,
`X[t]`, then the writeback of the authenticated address plus offset.

* `authDA_readCfg` / `authDB_readCfg`: a successful authentication keeps `readCfg`.
* `ldraProg` / `ldra_run`: the execute as a program. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
    IsaWitness.Std.BtiStep
open IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame authDA_readCfg :
  (fun (ptr modifier : BitVec 64) (combined : Bool) => AuthDA ptr modifier combined) using
      UserView.readCfg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame authDB_readCfg :
  (fun (ptr modifier : BitVec 64) (combined : Bool) => AuthDB ptr modifier combined) using
      UserView.readCfg

/-- The facts the SP alignment check and the SP writeback need survive a `readCfg`-preserving step.
  -/
theorem spReady_of_readCfg {s t : State} (h : UserView.readCfg t = UserView.readCfg s)
    (el0 : s.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true) :
    t.regs.PSTATE.EL = 0#2 ∧ noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true := by
  simp only [UserView.readCfg, Prod.mk.injEq] at h
  obtain ⟨he, -, -, hf, -⟩ := h
  have hfa : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hf]
  obtain ⟨a, b, c⟩ := h32
  exact ⟨he.trans el0, ⟨(hfa _).trans a, (hfa _).trans b, (hfa _).trans c⟩, (hfa _).trans h64⟩

theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (x y : SailM α) (f : α → SailM β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

/-! ## Reads -/

theorem ldraTail_reads (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb wbU : Bool) (acc :
    AccessDescriptor) :
    (ldraTail Rn Rt offset keyA wb wbU acc).Reads ldstReads := by
  have hr : ∀ a, (spCheckIf Rn (.call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
      setX Rt d (wbTail Rn wb wbU (a + offset)))).Reads ldstReads := fun a => by
    have h : (Prog.call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
        setX Rt d (wbTail Rn wb wbU (a + offset))).Reads ldstReads :=
      .call (fun _ _ _ => rfl) fun _ => setX_reads _ _ (wbTail_reads _ _ _ _)
    unfold spCheckIf
    split
    · exact spCheckProg_reads h
    · exact h
  have hc : ∀ b, (Prog.call (fun _ => ldraAuth keyA b) fun a => spCheckIf Rn (.call (fun _ =>
      .mem (.read (a + offset) 8 acc)) fun d =>
          setX Rt d (wbTail Rn wb wbU (a + offset)))).Reads ldstReads :=
    fun _ => .call (fun _ _ _ => rfl) fun _ => hr _
  unfold ldraTail ldraBase
  split
  · exact .peek (fun _ _ h => (sysEq_of_agree h).sp) hc
  · exact .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rn (toReadsList h)) hc

theorem ldraProg_reads (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb0 tc : Bool) :
    (ldraProg Rn Rt offset keyA wb0 tc).Reads ldstReads := by
  refine .bump <| accGPRProg_reads _ _ _ fun acc => ?_
  unfold ldraOverlap
  split
  · refine .choose fun v => ?_
    split
    · exact .raise fun _ _ _ => rfl
    · exact .raise fun _ _ _ => rfl
    · exact ldraTail_reads _ _ _ _ _ _ _
    · exact ldraTail_reads _ _ _ _ _ _ _
  · exact ldraTail_reads _ _ _ _ _ _ _

theorem FxA.of_fx {p : Prog} (h : Fx p) : FxA p :=
  ⟨h.w, calls_mono (fun _ hk => List.mem_append_left _ hk) h.c, h.k⟩

theorem ldraTail_fx (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb wbU : Bool) (acc :
    AccessDescriptor) :
    FxA (ldraTail Rn Rt offset keyA wb wbU acc) := by
  have hr : ∀ a, Fx (spCheckIf Rn (.call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
      setX Rt d (wbTail Rn wb wbU (a + offset)))) := fun a => by
    have h := readCall_fx (a + offset) 8 acc fun d =>
        setX_fx Rt d (wbTail_fx Rn wb wbU (a + offset))
    unfold spCheckIf
    split
    · exact spCheckProg_fx h
    · exact h
  have hc : ∀ b, FxA (Prog.call (fun _ => ldraAuth keyA b) fun a => spCheckIf Rn (.call (fun _ =>
      .mem (.read (a + offset) 8 acc)) fun d =>
          setX Rt d (wbTail Rn wb wbU (a + offset)))) := fun _ =>
    ⟨.call fun _ => (hr _).w,
     .call (fun _ => by simp [ldraAuth, Call.kind, ldraCalls]) fun _ => (FxA.of_fx (hr _)).c,
     .call fun _ => (hr _).k⟩
  unfold ldraTail ldraBase
  split
  · exact ⟨.peek fun _ => (hc _).w, .peek fun _ => (hc _).c, .peek fun _ => (hc _).k⟩
  · exact ⟨.peek fun _ => (hc _).w, .peek fun _ => (hc _).c, .peek fun _ => (hc _).k⟩

theorem ldraProg_fx (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb0 tc : Bool) :
    FxA (ldraProg Rn Rt offset keyA wb0 tc) := by
  have ho : ∀ acc, FxA (ldraOverlap (wb0 && Rn.toNat == Rt.toNat && Rn.toNat != 31) wb0 fun wb
      wbU =>
      ldraTail Rn Rt offset keyA wb wbU acc) := fun acc => by
    unfold ldraOverlap
    split
    · have h : ∀ v : Int, FxA (match Sail.Int.toNatChecked v with
          | 0 => nopProg
          | 1 => undefProg
          | 2 => ldraTail Rn Rt offset keyA true true acc
          | _ => ldraTail Rn Rt offset keyA false false acc) := fun v => by
        split
        · exact ⟨.raise, .raise, .raise⟩
        · exact ⟨.raise, .raise, .raise⟩
        · exact ldraTail_fx _ _ _ _ _ _ _
        · exact ldraTail_fx _ _ _ _ _ _ _
      exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c,
        .choose (by simp [ldstChoices]) fun _ => (h _).k⟩
    · exact ldraTail_fx _ _ _ _ _ _ _
  exact ⟨.bump <| .choose fun _ => .skip (.peek fun _ => (ho _).w),
    .bump <| .choose fun _ => .skip (.peek fun _ => (ho _).c),
    .bump <| .choose (show 769 ∈ ldstChoices by decide) fun _ => .skip (.peek fun _ => (ho _).k)⟩


theorem ldraWb_run (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) (S : State) (el0 :
    S.regs.PSTATE.EL = 0#2) :
    ldraWb Rn wb wbU a S = (wbTail Rn wb wbU a).run S := by
  unfold ldraWb wbTail setBase
  by_cases hn : Rn.toNat = 31
  · have hb : (Rn.toNat == 31) = true := by simp [hn]
    cases wb
    · exact speTail_run S
    cases wbU
    · simp only [↓reduceIte, Bool.false_eq_true, pure_bind, hn, hb, bind_assoc]
      exact setSP_run a speTail _ S el0 speTail_run
    · simp only [↓reduceIte, hn, hb, bind_assoc]
      exact unknown_run 64 _ _ S fun v => setSP_run _ speTail _ _ el0 speTail_run
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    cases wb
    · exact speTail_run S
    cases wbU
    · simp only [↓reduceIte, Bool.false_eq_true, pure_bind, hn, hb, bind_assoc]
      exact setX_run Rn hn a speTail _ S speTail_run
    · simp only [↓reduceIte, Bool.false_eq_true, hn, hb, bind_assoc]
      exact unknown_run 64 _ _ S fun v => setX_run Rn hn _ speTail _ _ speTail_run

theorem ldraRead_run (Rn Rt : BitVec 5) (offset : BitVec 64) (wb wbU : Bool) (acc :
    AccessDescriptor)
    (a : BitVec 64) (w : State) (hel : w.regs.PSTATE.EL = 0#2) :
    ldraModelTail Rn Rt offset wb wbU acc a w =
      (Prog.call (fun _ => .mem (.read (a + offset) 8 acc)) fun d =>
        setX Rt d (wbTail Rn wb wbU (a + offset))).run w := by
  have hRt := Rt.isLt
  unfold ldraModelTail
  simp only [Prog.run_call, Call.run, Mem.Call.run, bind_assoc]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    have hel2 := read_ok_el0 hres hel
    simp only [hres, setX, Prog.run_setRegs]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRt]
    simp only []
    rw [ldraWb_run]
    · congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
          <;> rfl
    · split <;> exact hel2
  · rename_i e s' hres
    simp only [hres]

theorem ldraTail_run (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb wbU : Bool) (acc :
    AccessDescriptor)
    (u : State) (el0 : u.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above u.regs)
    (h64 : featureAt u.regs .FEAT_AA64EL0 = true) :
    (((if (Rn.toNat == 31) = true then SP_read () else X_read (↑Rn.toNat) 64) >>= fun address =>
      (if keyA = true then (X_read 31 64 >>= fun w__3 => AuthDA address w__3 true)
        else (X_read 31 64 >>= fun w__5 => AuthDB address w__5 true)) >>= fun address =>
      if (Rn.toNat == 31) = true then
          (CheckSPAlignment () >>= fun _ => ldraModelTail Rn Rt offset wb wbU acc address)
        else ldraModelTail Rn Rt offset wb wbU acc address) : SailM Unit) u =
      (ldraTail Rn Rt offset keyA wb wbU acc).run u := by
  unfold ldraTail ldraBase spCheckIf
  by_cases hn : Rn.toNat = 31
  · have hb : (Rn.toNat == 31) = true := by simp [hn]
    simp only [hb, hn, ↓reduceIte, Prog.run_peek, bind_assoc]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 u el0)).trans ?_
    cases keyA <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, ldraAuth, Prog.run_call, Call.run, PacOp.run,
        beq_self_eq_true,
        bind_assoc]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec 31 u (by decide))).trans ?_
      simp (config := { decide := true }) only [↓reduceIte]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      split
      · rename_i v u' hres
        have hcfg : UserView.readCfg u' = UserView.readCfg u := by
          first
            | exact authDA_readCfg _ _ _ _ _ _ hres
            | exact authDB_readCfg _ _ _ _ _ _ hres
        obtain ⟨el0', h32', h64'⟩ := spReady_of_readCfg hcfg el0 h32 h64
        simp only [hres]
        refine spCheckProg_run _ _ u' el0' h32' h64' ?_
        have hr : (spCheckState u').regs = u'.regs := by
            simp [spCheckState, skipState_regs, bump_regs]
        exact ldraRead_run Rn Rt offset wb wbU acc v _ (hr ▸ el0')
      · rename_i e u' hres
        simp only [hres]
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, hn, Bool.false_eq_true, ↓reduceIte, Prog.run_peek, bind_assoc]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat u Rn.isLt)).trans ?_
    simp only [rd64, hn, ↓reduceIte]
    cases keyA <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, ldraAuth, Prog.run_call, Call.run, PacOp.run,
        bind_assoc]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec 31 u (by decide))).trans ?_
      simp (config := { decide := true }) only [↓reduceIte]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      split
      · rename_i v u' hres
        have hcfg : UserView.readCfg u' = UserView.readCfg u := by
          first
            | exact authDA_readCfg _ _ _ _ _ _ hres
            | exact authDB_readCfg _ _ _ _ _ _ hres
        obtain ⟨el0', -, -⟩ := spReady_of_readCfg hcfg el0 h32 h64
        simp only [hres]
        rw [ldraRead_run Rn Rt offset wb wbU acc v u' el0', Prog.run_call]
        rfl
      · rename_i e u' hres
        simp only [hres]

set_option maxHeartbeats 1000000 in
theorem ldra_run (Rn Rt : BitVec 5) (offset : BitVec 64) (keyA wb0 tc : Bool) (s : State) (hm :
    MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_pac .MemOp_LOAD Rn.toNat false
        offset Rt.toNat
      tc keyA wb0 s = (ldraProg Rn Rt offset keyA wb0 tc).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_pac
  simp only [ldraProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4580 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 4580 s)
      rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4580 s) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_LOAD false false tc (adDraw (bumpState 4580 s)) (bumpState 4580
      s).regs = acc
  generalize ht : skipState (accSites (bumpState 4580 s).regs) (bumpState 769 (bumpState 4580 s)) =
      t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have el0 : t.regs.PSTATE.EL = 0#2 := hrt ▸ hm.el0
  have h32 : noAArch32Above t.regs := hrt ▸ hm.noAArch32Above
  have h64 : featureAt t.regs .FEAT_AA64EL0 = true := hrt ▸ hm.aa64el0
  unfold ldraOverlap
  by_cases hov : (wb0 && Rn.toNat == Rt.toNat && Rn.toNat != 31) = true
  · have hw : wb0 = true := by simp only [Bool.and_eq_true] at hov; exact hov.1.1
    obtain ⟨v, hc, hg⟩ := wbld_pair t
    simp only [hov, ↓reduceIte, hg]
    rw [bind_assoc]
    refine (bind_okS hc).trans ?_
    rw [bind_assoc]
    generalize Sail.Int.toNatChecked v = r
    rcases r with _ | _ | _ | r
    · simp (config := { decide := true }) [rankLD, ArmFull.assert, PreSail.assert, EndOfInstruction,
        nopProg,
        sailThrow, PreSail.sailThrow, bind, EStateM.bind,
        pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    · simp (config := { decide := true }) [rankLD, ArmFull.assert, PreSail.assert, undefProg,
        sailThrow,
        PreSail.sailThrow, bind, EStateM.bind,
        pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    · refine (bind_okS (a := ()) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, ArmFull.assert, PreSail.assert, pure,
          EStateM.pure]
      refine (bind_okS (a := ((true, true) : Bool × Bool)) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, hw, pure, EStateM.pure]
      show _ = (ldraTail Rn Rt offset keyA true true acc).run (bumpState 1208 t)
      exact ldraTail_run Rn Rt offset keyA true true acc (bumpState 1208 t) el0 h32 h64
    · have h0 : (r + 1 + 1 + 1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h1 : (r + 1 + 1 + 1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (r + 1 + 1 + 1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
      refine (bind_okS (a := ()) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, h0, h1, h2, ArmFull.assert, PreSail.assert,
          pure, EStateM.pure]
      refine (bind_okS (a := ((false, false) : Bool × Bool)) (s' := bumpState 1208 t) ?_).trans ?_
      · simp (config := { decide := true }) [rankLD, h0, h1, h2, pure, EStateM.pure]
      show _ = (ldraTail Rn Rt offset keyA false false acc).run (bumpState 1208 t)
      exact ldraTail_run Rn Rt offset keyA false false acc (bumpState 1208 t) el0 h32 h64
  · simp only [hov, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ldraTail_run Rn Rt offset keyA wb0 false acc t el0 h32 h64

theorem eodWA_fx (b : Bool) {k : Prog} (hk : FxA k) : FxA (EodCases.eodW b k) := by
  unfold EodCases.eodW EodCases.bteCall
  split
  · exact ⟨.test (.call fun _ => hk.w) hk.w,
      .test (.call (fun _ => by simp [Call.kind, Exc.kind, ldraCalls, ldstCalls]) fun _ => hk.c)
          hk.c,
      .test (.call fun _ => hk.k) hk.k⟩
  · exact hk

theorem raiseA_fx (e : State → exception) : FxA (.raise e) := ⟨.raise, .raise, .raise⟩

namespace EodEffectsA

variable {F : Type}

end EodEffectsA

end IsaWitness.Std.LdstKit
