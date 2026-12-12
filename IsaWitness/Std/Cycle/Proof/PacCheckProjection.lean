/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SysAccessProjection
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3PacTail
import all IsaWitness.Std.Cycle.Proof.S3PacStrip
import all IsaWitness.Std.Cycle.Proof.S3PacKeyed
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D381/A40 PacCheckProjection, stages 1 and 2: PAC results at the start projection

Stage 1, the ok path: a keyed PAC leaf that returns changes only the round-constant state `RC`, which is not a
projected location. So `ExecInvP W sX` is kept (`execInvP_of_rcOnly`, `runOK2P_of_rcFramed`).

Stage 2, the EL1 / EL2 taken exits: the EL2 PAC trap (`pacTrapEL2_proj`) and the authentication failure
(`pacFail_proj`) take the exception at the PAC call with return address the call's PC and offset 0. The entry is
epilogue-ready at the start projection (via `faultingPC_projection`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Stage 1: the RC-only ok path -/

/-- **`ExecInvP` after an RC-only step.** -/
theorem execInvP_of_rcOnly {W : Footprint} {sX u t : State} (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hs : ExecInvP W sX u)
    (hr : Register.RC.set (Register.RC.get u.regs) t.regs = u.regs) (hm : t.mem = u.mem) (htg : t.tags = u.tags) :
    ExecInvP W sX t := by
  refine ⟨execInvW_of_rcOnly hWd hRC hs.1 hr hm htg, ?_⟩
  have ht : t.regs = Register.RC.set (Register.RC.get t.regs) u.regs := by
    rw [← hr]
    generalize Register.RC.get u.regs = c
    generalize t.regs = r
    cases r; rfl
  have hfr : Footprint.Frames [.field .RC] (Register.RC.set (Register.RC.get t.regs)) := by
    intro r; cases r; rfl
  have ag := agree_of_disjointP hfr (ls := userLocs) (by decide +kernel) u.regs
  intro k hk
  exact UserView.LocAlg.agreeAt_trans (hs.2 k hk) (by rw [ht]; exact ag k hk)

/-- **RC-framed runs keep `ExecInvP`.** -/
theorem runOK2P_of_rcFramed {α : Type} {W : Footprint} {sX t : State} {Iw E : State → Prop}
    (hWd : W.Pairwise Exception.Disj) (hRC : Loc.field .RC ∈ W) (ht : ExecInvP W sX t) {m : SailM α}
    (h : RcFramed m t) : RunOK2 (ExecInvP W sX) Iw E (m t) := by
  obtain ⟨v, t', hrun, hr, hm, htg⟩ := h
  rw [hrun]
  exact execInvP_of_rcOnly hWd hRC ht hr hm htg

/-! ## Stage 2: the EL1 / EL2 taken exits -/

/-- An EL1 / EL2 entry handed off at the call's PC with offset 0 ends epilogue-ready at the start projection. -/
theorem pacEntry12_proj {sX t : State} (hE : ExecW sX t) (hp : projRegs t = projRegs sX) {m : SailM Unit}
    {kind : Exception} {el : BitVec 2} (hLive : EntryLivenessKind kind)
    (hFarC : (ExceptionClass.ofException kind).writesFar = false)
    (hel : el = 1#2 ∨ el = 2#2) (hEl2 : el = 2#2 → (Regime.el2Enabled t).1 = true)
    (hLead : Lead m t (fun next => ∃ rec : ExceptionRecord, rec.exceptype = kind ∧ rec.pavalid = false ∧
      next = AArch64_TakeException el rec t.regs._PC 0)) :
    ∃ out, m t = .error (.User (.Error_ExceptionTaken ())) out ∧ CycleEpilogueReady out ∧
      projRegs out = projRegs sX := by
  obtain ⟨hExec, ⟨hSync, hA64Enc⟩, _, _, _, _⟩ := execW_iff.1 hE
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hEq⟩ := hLead
  have hEncNe : t.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [thisInstrA64_iff.1 hA64Enc]; intro h; cases h
  have hLive' : EntryLivenessKind rec.exceptype := by rw [hKind]; exact hLive
  have hFarC' : (ExceptionClass.ofException rec.exceptype).writesFar = false := by rw [hKind]; exact hFarC
  obtain ⟨final, hTake, -⟩ :=
    taken_of_handoff_edscr t before el rec t.regs._PC 0 hExec hSync hEncNe same hel hEl2 hLive' hNoPa hFarC'
  have lvl : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    rcases hel with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have avail : haveEL t.regs el = true := by
    rcases hel with rfl | rfl
    · rfl
    · exact el2Enabled_haveEL t (hEl2 rfl)
  obtain ⟨-, -, -, proj, ready, -⟩ := faultingPC_projection hExec hSync same lvl avail (fun h => hEl2 h) hTake
  exact ⟨final, hEq.trans hTake, ready, proj.trans hp⟩

/-- **(T1) The EL2 PAC trap.** -/
theorem pacTrapEL2_proj {sX t : State} (hE : ExecW sX t) (hp : projRegs t = projRegs sX)
    (h2 : SimdAccess.el2At t.regs = true) :
    ∃ out, TrapPACUse EL2 t = .error (.User (.Error_ExceptionTaken ())) out ∧ CycleEpilogueReady out ∧
      projRegs out = projRegs sX := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 hE
  have cfg := execConfig_of_ready hExec hSync
  have hav : haveEL t.regs EL2 = true := by
    rw [SimdAccess.haveEL2_eq t.regs cfg.noAArch32Above]
    have h := h2; unfold SimdAccess.el2At at h; exact (Bool.and_eq_true_iff.mp h).1
  exact pacEntry12_proj hE hp ((entryLivenessKind_iff _).2 (by simp)) rfl (.inr rfl)
    (fun _ => el2Enabled_of_el2At hExec.1.user h2) (pacTrap_handoff EL2 t cfg.el0 (by decide) hav)

/-- **(T2) The PAC authentication failure.** -/
theorem pacFail_proj {sX t : State} (hE : ExecW sX t) (hp : projRegs t = projRegs sX) (code : BitVec 2) :
    ∃ out, AArch64_PACFailException code t = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ projRegs out = projRegs sX := by
  obtain ⟨hExec, _, _, _, _, _⟩ := execW_iff.1 hE
  have hel : undefTarget (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) = 1#2 ∨
      undefTarget (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) = 2#2 := by
    rw [undefTarget_eq]; split
    · exact .inr rfl
    · exact .inl rfl
  exact pacEntry12_proj hE hp ((entryLivenessKind_iff _).2 (by simp)) rfl hel
    (undefTarget_el2 _ _) (pacFail_handoff code t hExec.1.user)

/-! ## Stage 3: the keyed tail, the leaves and the call -/

/-- The projected EL3 PAC trap: the named premise of stage 3 (l4-fidelity supplies it). -/
@[expose] def PacEl3TrapP (W : Footprint) (sX : State) : Prop :=
  ∀ t : State, ExecInvP W sX t → SimdAccess.hasEL3 t.regs = true →
    _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1 →
    RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX) (TrapPACUse EL3 t)

private theorem taken_projEnd {α : Type} {Is : State → Prop} {sX out : State} {r : EStateM.Result (Sail.Error exception) State α}
    (hr : r = .error (.User (.Error_ExceptionTaken ())) out) (ready : CycleEpilogueReady out)
    (proj : projRegs out = projRegs sX) : RunOK2 Is (fun u => projRegs u = projRegs sX) (ProjEnd sX) r := by
  rw [hr]
  refine (runOK2_user _ out).2 ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact fun _ => ⟨ready, proj⟩

/-- **The projected keyed tail.** -/
theorem keyedTail_runOK2P {W : Footprint} {sX t : State} (ht : ExecInvP W sX t) (hP : PacEl3TrapP W sX)
    {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {tr2 tr3 : Bool} {body : SailM (BitVec 64)}
    (h2 : tr2 = true → SimdAccess.el2At t.regs = true)
    (h3 : tr3 = true → SimdAccess.hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1)
    (hBody : tr2 = false → tr3 = false →
      RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX) (body t)) :
    RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX)
      (keyedTail k2 k3 x en tr2 tr3 body t) := by
  have hE : ExecW sX t := (execInv_iff.1 (execInvW_iff.1 ht.1).1).1
  have hp := projRegs_of_execInvP ht
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 hE
  have cfg := execConfig_of_ready hExec hSync
  have hHalt : haltedAt t.regs = false := haltedAt_of_off ((cycleExecReady_iff t).1 hExec).1.off
  have hPri := undefPriority_notHalted' t hHalt
  have hUnd := undef_notHalted' t hHalt
  have trap2 (h : SimdAccess.el2At t.regs = true) :
      RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX)
        ((TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t) := by
    obtain ⟨out, hrun, ready, proj⟩ := pacTrapEL2_proj hE hp h
    refine runOK2_bind_notOk (fun v t' e => by rw [hrun] at e; cases e) ?_
    exact taken_projEnd hrun ready proj
  have trap3 (h3a : SimdAccess.hasEL3 t.regs = true)
      (h3b : _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1) :
      RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX)
        ((TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t) := by
    have hav : haveEL t.regs EL3 = true := (SimdAccess.haveEL3_eq t.regs cfg.noAArch32Above).trans h3a
    exact runOK2_bind_notOk (trapPAC_notOk EL3 t cfg.el0 (by decide) hav) (hP t ht h3a h3b)
  by_cases hen : en = 0#1
  · subst hen
    have hrun : keyedTail k2 k3 x 0#1 tr2 tr3 body t = .ok x t := by
      simp only [keyedTail, beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
    rw [hrun]; exact ht
  · have hne : (en == 0#1) = false := beq_eq_false_iff_ne.2 hen
    cases tr2 <;> cases tr3
    · have hrun : keyedTail k2 k3 x en false false body t = body t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
      rw [hrun]; exact hBody rfl rfl
    · obtain ⟨h3a, h3b⟩ := h3 rfl
      have hrun : keyedTail k2 k3 x en false true body t =
          (TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, hPri, hUnd]
      rw [hrun]; exact trap3 h3a h3b
    · have hrun : keyedTail k2 k3 x en true false body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
      rw [hrun]; exact trap2 (h2 rfl)
    · have hrun : keyedTail k2 k3 x en true true body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, hPri]
      rw [hrun]; exact trap2 (h2 rfl)

/-- **The projected keyed-leaf lemma.** -/
theorem runOK2P_of_keyedPrefix {W : Footprint} {sX u : State} (hs : ExecInvP W sX u) (hP : PacEl3TrapP W sX)
    {m body : SailM (BitVec 64)} (hK : KeyedPrefix m u body)
    (hBody : ∀ t, ExecInvP W sX t → t.regs = u.regs →
      RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX) (body t)) :
    RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX) (m u) := by
  obtain ⟨k2, k3, x, en, tr2, tr3, t, hrun, hr, hm, htg, h2, h3⟩ := hK
  have ht : ExecInvP W sX t := execInvP_same hr hm htg hs
  rw [hrun]
  exact keyedTail_runOK2P ht hP (fun h => by rw [hr]; exact h2 h) (fun h => by rw [hr]; exact h3 h)
    (fun _ _ => hBody t ht hr)

/-- **PacCheckProjection: the `Call.pac` obligation at `ExecInvP`** (stage 4, the `hCall` form of `error_projection`),
with the EL3 trap as the premise `PacEl3TrapP`. -/
theorem pac_runOK2P {W : Footprint} {sX u : State} (hC : GapCtx W sX) (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hs : ExecInvP W sX u) (hP : PacEl3TrapP W sX) (op : PacOp) :
    RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) (ProjEnd sX) ((Call.pac op).run u) := by
  have hB : DataMemoryBacked sX := dataMemoryBacked_of_gapCtx hC
  have hM : PacMtxOK sX.regs := pacMtxOK_gap hC
  have hI := hs.1
  cases op with
  | strip p d =>
    have hW : ExecW sX u := hI.1.1
    have ready := (cycleExecReady_iff u).1 hW.1
    have user := ready.1.user
    have hcfg : (Translate.cfgAt u (BitVec.replicateBits (stripHalf p) 64)).isSome := by
      rw [hW.2.2.2.2.1]; exact hB.cfg _
    obtain ⟨v, t, hrun⟩ := strip_returns p d u user.el0 user.noAArch32Above user.securityEncoding ready.2 hcfg
    have hf := strip_regsMemTags p d u v t hrun
    change RunOK2 _ _ _ (Strip p d u)
    rw [hrun]
    exact execInvP_same (congrArg Prod.fst hf) (congrArg (fun x => x.2.1) hf) (congrArg (fun x => x.2.2) hf) hs
  | add k p m =>
    exact runOK2P_of_keyedPrefix hs hP (keyedPrefix_add hI k p m)
      (fun t ht _ => runOK2P_of_rcFramed hWd hRC ht
        (addPAC_rcFramed p m _ _ hB ht.1.1.1 (pacMtxOK_of_execInvW ht.1 hM)))
  | auth k p m c =>
    refine runOK2P_of_keyedPrefix hs hP (keyedPrefix_auth hI k p m c) (fun t ht _ => ?_)
    rcases auth_rcFramed (E := fun out => CycleEpilogueReady out ∧ projRegs out = projRegs sX)
        p m (pacKeyBits k u.regs) k.isData k.keyNum c hB ht.1.1.1 (pacMtxOK_of_execInvW ht.1 hM)
        (fun t1 hr hm htg code => by
          have h1 := execInvP_of_rcOnly hWd hRC ht hr hm htg
          obtain ⟨out, hrun, ready, proj⟩ :=
            pacFail_proj (execInv_iff.1 (execInvW_iff.1 h1.1).1).1 (projRegs_of_execInvP h1) code
          exact ⟨out, hrun, ready, proj⟩)
      with hOk | ⟨final, hrun, ready, proj⟩
    · exact runOK2P_of_rcFramed hWd hRC ht hOk
    · exact taken_projEnd hrun ready proj
  | addGeneric x y =>
    exact runOK2P_of_keyedPrefix hs hP (keyedPrefix_ga hI x y)
      (fun t ht _ => runOK2P_of_rcFramed hWd hRC ht (gaBody_rcFramed x y _ t))

end
end IsaWitness.Std.Cycle.Proof
