/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreComposeMono
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.UserPacCheckDefs
import IsaWitness.ModelIface.Step.Internal.UserPacCheckDefs
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Prefix

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive (keeps_occ_draw)
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsaWitness.Std.Translate IsaWitness.ModelIface.Arch.S3PacWpDet

variable [IsaWitness.ModelIface.Step.StepFacts] {W : Footprint} {sX : State}
    {P : Regs → Prop} {Iw E : State → Prop}

variable [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

private theorem trackedTail {t : State} (ht : Track W sX P t) (trap : TrapExit W sX P E)
    {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {tr2 tr3 : Bool} {body : SailM (BitVec 64)}
    (h2 : tr2 = true → SimdAccess.el2At t.regs = true)
    (h3 : tr3 = true → SimdAccess.hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1)
    (hBody : tr2 = false → tr3 = false → StepOK (Track W sX P) Iw E (body t)) :
    StepOK (Track W sX P) Iw E (keyedTail k2 k3 x en tr2 tr3 body t) := by
  have hHalt : haltedAt t.regs = false := haltedAt_of_off ht.1.1.1.1.1.off
  have hPri := undefPriority_notHalted' t hHalt
  have hUnd := undef_notHalted' t hHalt
  have trap2 (h : SimdAccess.el2At t.regs = true) :
      StepOK (Track W sX P) Iw E
        ((TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t) := by
    obtain ⟨out, hrun, hDone⟩ := trap t EL2 ht (.inl ⟨rfl, h⟩)
    refine stepOK_bind_notOk (fun v t' e => by rw [hrun] at e; cases e) ?_

    rw [hrun]
    exact ⟨by simp [IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩
  have trap3 (h : SimdAccess.hasEL3 t.regs = true) :
      StepOK (Track W sX P) Iw E
        ((TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t) := by
    obtain ⟨out, hrun, hDone⟩ := trap t EL3 ht (.inr ⟨rfl, h⟩)
    refine stepOK_bind_notOk (fun v t' e => by rw [hrun] at e; cases e) ?_
    rw [hrun]
    exact ⟨by simp [IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩
  by_cases hen : en = 0#1
  · subst hen
    have hrun : keyedTail k2 k3 x 0#1 tr2 tr3 body t = .ok x t := by
      simp only [keyedTail, beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
    rw [hrun]; exact ht
  · have hne : (en == 0#1) = false := beq_eq_false_iff_ne.2 hen
    cases tr2 <;> cases tr3
    · have hrun : keyedTail k2 k3 x en false false body t = body t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure]
      rw [hrun]; exact hBody rfl rfl
    · obtain ⟨h3a, _⟩ := h3 rfl
      have hrun : keyedTail k2 k3 x en false true body t =
          (TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          hPri, hUnd]
      rw [hrun]; exact trap3 h3a
    · have hrun : keyedTail k2 k3 x en true false body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure]
      rw [hrun]; exact trap2 (h2 rfl)
    · have hrun : keyedTail k2 k3 x en true true body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, hPri]
      rw [hrun]; exact trap2 (h2 rfl)


private theorem trackedPrefix {u : State} (hi : Track W sX P u) (trap : TrapExit W sX P E)
    {m body : SailM (BitVec 64)} (hK : KeyedPrefix m u body)
    (hBody : ∀ t, Track W sX P t → t.regs = u.regs → StepOK (Track W sX P) Iw E (body t)) :
    StepOK (Track W sX P) Iw E (m u) := by
  obtain ⟨k2, k3, x, en, tr2, tr3, t, hrun, hr, hm, htg, h2, h3⟩ := hK
  have ht : Track W sX P t := ⟨sI_same u t hr hm htg hi.1, by rw [hr]; exact hi.2⟩
  rw [hrun]
  exact trackedTail ht trap
    (fun h => by rw [hr]; exact h2 h) (fun h => by rw [hr]; exact h3 h)
    (fun _ _ => hBody t ht hr)

theorem pacTracked
    [IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hCfgLocal : ∀ (s t : State) (va : BitVec 64),
      Agree ArchFacts.translationControlLocs s.regs t.regs →
      Translate.cfgAt t va = Translate.cfgAt s va)

    {u : State}
    (hB : DataMemoryBacked sX)
    (hM : featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true)
    (hWd : W.Pairwise Exception.Disj)

    (hi : Track W sX P u) (hRC : Loc.field .RC ∈ W)
    (keep : ∀ a b : Regs, Register.RC.set (Register.RC.get a) b = a → P a → P b)
    (trap : TrapExit W sX P E)
    (fail : ∀ t, Track W sX P t → ∀ code, ∃ out, AArch64_PACFailException code t =
      .error (.User (.Error_ExceptionTaken ())) out ∧ E out)
    (op : PacOp) : StepOK (Track W sX P) Iw E ((Call.pac op).run u) := by
  have rc {t z : State} (ht : Track W sX P t)
      (hr : Register.RC.set (Register.RC.get t.regs) z.regs = t.regs)
      (hm : z.mem = t.mem) (hg : z.tags = t.tags) : Track W sX P z :=
    ⟨execInvW_of_rcOnly hCfgLocal hWd hRC ht.1 hr hm hg, keep _ _ hr ht.2⟩
  have frame {t : State} (ht : Track W sX P t) {m : SailM (BitVec 64)}
      (h : RcFramed m t) : StepOK (Track W sX P) Iw E (m t) := by
    obtain ⟨v, z, run, hr, hm, hg⟩ := h
    rw [run]
    exact rc ht hr hm hg
  have hI := hi.1
  cases op with
  | strip ptr data =>
    have hC : StripCfgAt sX ptr := hB.cfg _
    have hW : ExecW sX u := hI.1.1
    have ready := hW.1
    have user := ready.1.user
    have hcfg : (cfgAt u (BitVec.replicateBits (stripHalf ptr) 64)).isSome := by
      rw [hW.2.2.2.2.1]; exact hC
    obtain ⟨v, t, hrun⟩ := strip_returns ptr data u user.el0 user.noAArch32Above
        user.securityEncoding
      ready.2 hcfg
    have hf := strip_regsMemTags ptr data u v t hrun
    change StepOK _ _ _ (Strip ptr data u)
    rw [hrun]

    exact ⟨sI_same u t (congrArg Prod.fst hf) (congrArg (fun x => x.2.1) hf)
      (congrArg (fun x => x.2.2) hf) hI, by
        rw [show t.regs = u.regs from congrArg Prod.fst hf];
        exact hi.2⟩
  | add k p m =>
    exact trackedPrefix hi trap (keyedPrefix_add hI k p m)
      (fun t ht _ => frame ht
        (addPAC_rcFramed p m _ _ hB ht.1.1.1 (pacMtxOK_of_execInvW ht.1 hM)))
  | auth k p m c =>
    refine trackedPrefix hi trap (keyedPrefix_auth hI k p m c)
      (fun t ht _ => ?_)
    rcases auth_rcFramed (E := E) p m (pacKeyBits k u.regs) (pacKeyIsData k) (pacKeyNum k) c
        hB ht.1.1.1 (pacMtxOK_of_execInvW ht.1 hM)
        (fun t1 hr hm htg code =>
          fail t1 (rc ht hr hm htg) code)
      with ⟨v, t', hrun, hr, hm, htg⟩ | ⟨out, hrun, hDone⟩
    · rw [hrun]; exact rc ht hr hm htg
    · rw [hrun]; exact ⟨by simp [IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩
  | addGeneric p m =>
    exact trackedPrefix hi trap (keyedPrefix_ga hI p m)
      (fun t ht _ => frame ht (gaBody_rcFramed p m _ t))

end IsaWitness.ModelIface.Step.S3Pac
