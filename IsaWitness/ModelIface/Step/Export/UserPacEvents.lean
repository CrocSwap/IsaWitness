/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Pac.Prefix
public import IsaWitness.ModelIface.Step.Interface.UserPacEntry
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Exc
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents

/-! # User Lane L2 (`#131`): full event preservation for `Strip`, `AddPACIA`, `AddPACIB` -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3Pac IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.Export.UserPacEvents
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

source_success_projection_frame strip_events :
  (fun (addr : BitVec 64) (data : Bool) => Strip addr data) using
    (fun (s : SequentialState Regs oracleChoiceSource) => s.events)

source_success_projection_frame addPACIA_events :
  (fun (p m : BitVec 64) => AddPACIA p m) using
    (fun (s : SequentialState Regs oracleChoiceSource) => s.events)

source_success_projection_frame addPACIB_events :
  (fun (p m : BitVec 64) => AddPACIB p m) using
    (fun (s : SequentialState Regs oracleChoiceSource) => s.events)

private theorem skipState_events (ks : List Nat) (s : State) :
    (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_mem_local (ks : List Nat) (s : State) :
    (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_tags_local (ks : List Nat) (s : State) :
    (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem el3SddPriority_false [IsaWitness.ModelIface.ModelFacts.ForArch]
    (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndefPriority () s = .ok false s := by
  simp only [EL3SDDUndefPriority, IsaWitness.Std.halted_run, running, Bool.false_eq_true,
    ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]

private theorem el3Sdd_false [IsaWitness.ModelIface.ModelFacts.ForArch]
    (s : State) (running : haltedAt s.regs = false) :
    EL3SDDUndef () s = .ok false s := by
  simp only [EL3SDDUndef, IsaWitness.Std.halted_run, running, Bool.false_eq_true,
    ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]

private theorem keyedTail_err_events
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPE : IsaWitness.ModelIface.Step.UserPacEntry.Facts]
    {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {tr2 tr3 : Bool}
    {body : SailM (BitVec 64)} {sX t : State}
    (hExec : ExecW sX t) (running : haltedAt t.regs = false)
    (h2 : tr2 = true → el2At t.regs = true)
    (h3 : tr3 = true → hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1)
    (hBody : ∃ v z, body t = .ok v z)
    {e : Sail.Error exception} {out : State}
    (herr : keyedTail k2 k3 x en tr2 tr3 body t = .error e out) :
    out.events = t.events := by
  unfold keyedTail at herr
  by_cases hen : (en == 0#1) = true
  · simp [hen, pure, EStateM.pure] at herr
  simp only [hen, Bool.false_eq_true, ↓reduceIte] at herr
  have hp : (if tr3 = true then EL3SDDUndefPriority () else pure false) t = .ok false t := by
    cases tr3 <;> simp [el3SddPriority_false t running, pure, EStateM.pure]
  change EStateM.bind (if tr3 = true then EL3SDDUndefPriority () else pure false) _ t = _ at herr
  rw [EStateM.bind, hp] at herr
  simp only [Bool.false_eq_true, ↓reduceIte] at herr
  cases tr2 with
  | true =>
    simp only [↓reduceIte] at herr
    have frame := hExec.2.1
    obtain ⟨rec, entry, u, lvl, same, ctx, quiet, take, run, _⟩ :=
      hPE.pac_take t hExec.1 frame.1.1 frame.1.2.1 frame.2 EL2 (.inl ⟨rfl, h2 rfl⟩)
    change EStateM.bind (TrapPACUse EL2) _ t = _ at herr
    rw [EStateM.bind, take] at herr
    cases herr
    exact (takeException_events _ rec _ _ entry out same ctx _ quiet).trans lvl.2.2.2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at herr
    cases tr3 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at herr
      obtain ⟨v, z, hb⟩ := hBody
      rw [hb] at herr; cases herr
    | true =>
      simp only [↓reduceIte] at herr
      change EStateM.bind (EL3SDDUndef ()) _ t = _ at herr
      rw [EStateM.bind, el3Sdd_false t running] at herr
      simp only [Bool.false_eq_true, ↓reduceIte] at herr
      have frame := hExec.2.1
      obtain ⟨rec, entry, u, lvl, same, ctx, quiet, take, run, _⟩ :=
        hPE.pac_take t hExec.1 frame.1.1 frame.1.2.1 frame.2 EL3
          (.inr ⟨rfl, (h3 rfl).1⟩)
      change EStateM.bind (TrapPACUse EL3) _ t = _ at herr
      rw [EStateM.bind, take] at herr
      cases herr
      exact (takeException_events _ rec _ _ entry out same ctx _ quiet).trans lvl.2.2.2

private theorem keyedPre_run_events [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    (a b c : Nat) (hi lo : SailM (BitVec 64)) (H L : Regs → BitVec 64)
    (hH : ∀ s : State, hi s = .ok (H s.regs) s)
    (hL : ∀ s : State, lo s = .ok (L s.regs) s)
    (e1 e2 e3 : BitVec 64 → BitVec 1) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ t, keyedPre a b c hi lo e1 e2 e3 s = .ok (
      Sail.BitVec.extractLsb (H s.regs) 63 0 +++ Sail.BitVec.extractLsb (L s.regs) 63 0,
      (if hostAt s.regs then e2 (Register.SCTLR_EL2.get s.regs)
        else e1 (Register.SCTLR_EL1.get s.regs)),
      (el2At s.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) &&
        ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) ||
          (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1))),
      Regime.haveEL s.regs EL3 &&
        (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events := by
  let start := skipState [a, b, c] s
  let A := skipState (LdstKit.regime0Sites s.regs) start
  let B := skipState (el2Sites s.regs) A
  have sameStart : start.regs = s.regs := IsaWitness.Std.skipState_regs _ _
  have sameA : A.regs = s.regs := (IsaWitness.Std.skipState_regs _ _).trans sameStart
  have sameB : B.regs = s.regs := (IsaWitness.Std.skipState_regs _ _).trans sameA
  have memB : B.mem = s.mem :=
    (skipState_mem_local _ A).trans ((skipState_mem_local _ _).trans (skipState_mem_local _ _))
  have tagsB : B.tags = s.tags :=
    (skipState_tags_local _ A).trans ((skipState_tags_local _ _).trans (skipState_tags_local _ _))
  have evB : B.events = s.events :=
    (skipState_events _ A).trans ((skipState_events _ _).trans (skipState_events _ _))
  have s1 : S1TranslationRegime__1 () start = .ok (LdstKit.regime0 s.regs) A := by
    have el : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
    have query := LdstKit.s1Regime0_run' start (sameStart.symm ▸ cfg.noAArch32Above)
      (sameStart.symm ▸ cfg.aa64el0)
    rw [sameStart] at query
    simp only [S1TranslationRegime__1, Bind.bind, EStateM.bind, PreSail.readReg_apply, el, query, A]
  have el2 : EL2Enabled () A = .ok (el2At s.regs) B :=
    Mem.el2_run s.regs cfg.noAArch32Above cfg.aa64el0 A sameA
  have el3 : HaveEL EL3 B = .ok (Regime.haveEL s.regs EL3) B := by
    rw [IsaWitness.Std.Regime.haveEL_run, sameB]
  have init : bumpState c (bumpState b (bumpState a s)) = start := rfl
  refine ⟨B, ?_, sameB, memB, tagsB, evB⟩
  cases host : hostAt s.regs <;> cases e2' : el2At s.regs <;>
    cases api2 : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases e2h : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases has3 : Regime.haveEL s.regs EL3 <;>
    simp only [keyedPre, Bind.bind, EStateM.bind, IsaWitness.Std.occLabel_run, hH, hL,
      PreSail.undefined_bool_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, PreSail.readReg_apply, pure, EStateM.pure, init,
      s1, el2, el3, sameStart, sameA, sameB, host, e2', api2, tge, e2h, has3, LdstKit.regime0,
      EL0, EL1, EL2, pstate_get, cfg.el0, Bool.false_eq_true, Bool.and_false, Bool.false_and,
      Bool.true_and, Bool.and_true, Bool.or_true, Bool.or_false,
      beq_self_eq_true, BitVec.reduceBEq, ↓reduceIte]
  all_goals rfl

private theorem readReg_ok_local {α : Type} (r : RegisterRef Regs α) (s : State) :
    readReg r s = .ok (r.get s.regs) s := by
  first | rfl | simp only [PreSail.readReg_apply]

theorem addPACIA_err_events
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.UserPacEntry.Facts]
    [IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX)
    (hM : featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true)
    (hI : ExecInvW W sX u) (running : haltedAt u.regs = false)
    (p m : BitVec 64) {e : Sail.Error exception} {out : State}
    (herr : AddPACIA p m u = .error e out) : out.events = u.events := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := hI.1.1
  have cfg : ReadyBtiStep.ExecutionConfig u.regs := ⟨hExec.1.user.el0, hExec.1.user.aarch64,
    hExec.1.user.aa64el0, hExec.1.user.noAArch32Above, hSync.1.2.2.2.2.2.2.2.2⟩
  obtain ⟨t, hrun, hr, hm, htg, hev⟩ := keyedPre_run_events 1299 1300 1301
    (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r)
    (readReg_ok_local _) (readReg_ok_local _)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA u cfg
  rw [split_AddPACIA, Regime.bind_okS hrun] at herr
  have htI := sI_same u t hr hm htg hI
  obtain ⟨v, z, hb, _, _, _⟩ :=
    addPAC_rcFramed p m _ false hB htI.1.1 (pacMtxOK_of_execInvW htI hM)
  have h2 : (el2At u.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get u.regs) == 0#1) &&
      ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) ||
        (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get u.regs) == 0#1))) = true →
      el2At t.regs = true := fun h => by
    rw [hr]; simp only [Bool.and_eq_true] at h; exact h.1.1
  have h3 : (Regime.haveEL u.regs EL3 &&
      (_get_SCR_EL3_Type_API (Register.SCR_EL3.get u.regs) == 0#1)) = true →
      hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1 := fun h => by
    rw [hr]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, h.2⟩
    simpa [hasEL3, Regime.haveEL, EL0, EL1, EL2, EL3, hExec.1.user.noAArch32Above.2.2] using h.1
  exact (keyedTail_err_events htI.1.1 (hr.symm ▸ running) h2 h3 ⟨v, z, hb⟩ herr).trans hev

theorem addPACIB_err_events
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.UserPacEntry.Facts]
    [IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
    {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX)
    (hM : featureAt sX.regs .FEAT_MTE4 = true → featureAt sX.regs .FEAT_PAuth2 = true)
    (hI : ExecInvW W sX u) (running : haltedAt u.regs = false)
    (p m : BitVec 64) {e : Sail.Error exception} {out : State}
    (herr : AddPACIB p m u = .error e out) : out.events = u.events := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := hI.1.1
  have cfg : ReadyBtiStep.ExecutionConfig u.regs := ⟨hExec.1.user.el0, hExec.1.user.aarch64,
    hExec.1.user.aa64el0, hExec.1.user.noAArch32Above, hSync.1.2.2.2.2.2.2.2.2⟩
  obtain ⟨t, hrun, hr, hm, htg, hev⟩ := keyedPre_run_events 1304 1305 1306
    (readReg Register.APIBKeyHi_EL1) (readReg Register.APIBKeyLo_EL1)
    (fun r => Register.APIBKeyHi_EL1.get r) (fun r => Register.APIBKeyLo_EL1.get r)
    (readReg_ok_local _) (readReg_ok_local _)
    _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB _get_SCTLR_EL3_Type_EnIB u cfg
  rw [split_AddPACIB, Regime.bind_okS hrun] at herr
  have htI := sI_same u t hr hm htg hI
  obtain ⟨v, z, hb, _, _, _⟩ :=
    addPAC_rcFramed p m _ false hB htI.1.1 (pacMtxOK_of_execInvW htI hM)
  have h2 : (el2At u.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get u.regs) == 0#1) &&
      ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) ||
        (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get u.regs) == 0#1))) = true →
      el2At t.regs = true := fun h => by
    rw [hr]; simp only [Bool.and_eq_true] at h; exact h.1.1
  have h3 : (Regime.haveEL u.regs EL3 &&
      (_get_SCR_EL3_Type_API (Register.SCR_EL3.get u.regs) == 0#1)) = true →
      hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1 := fun h => by
    rw [hr]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, h.2⟩
    simpa [hasEL3, Regime.haveEL, EL0, EL1, EL2, EL3, hExec.1.user.noAArch32Above.2.2] using h.1
  exact (keyedTail_err_events htI.1.1 (hr.symm ▸ running) h2 h3 ⟨v, z, hb⟩ herr).trans hev


theorem fpAccessTrap_events
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    (target : BitVec 2) (s : State) (phase : CycleExecReady s)
    (live : EntryLivenessConfig s.regs) (off : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64)
    (route : target = EL1 ∨ (target = EL2 ∧ el2At s.regs = true) ∨ target = EL3) :
    ∃ t, AArch64_AdvSIMDFPAccessTrap target s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.events = s.events := by
  have user := phase.1.user
  obtain ⟨next, mid, ⟨rec, el, casesEl, pa, eq⟩, same, lead⟩ :=
    IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff target s
      user.noAArch32Above user.aa64el0 user.aarch64
  have levels : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ el = EL3 := by
    rcases casesEl with ⟨rfl, h, _⟩ | ⟨rfl, _⟩
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact route
  have he : el = EL2 → (Regime.el2Enabled s).1 = true := by
    rw [SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    rcases levels with rfl | ⟨rfl, h⟩ | rfl
    · intro h; cases h
    · exact fun _ => h
    · intro h; cases h
  have kind : EntryReportKind rec.exceptype := by
    rcases casesEl with ⟨_, _, h⟩ | ⟨_, h⟩ <;>
      simp [h, EntryReportKind]
  obtain ⟨record, before, t, eqRegs, ctx, quiet, taken, run, _⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.routed_take_pf s phase live off enc el
      (levels.imp_right (Or.imp_left And.left)) he
      (m := AArch64_AdvSIMDFPAccessTrap target) kind
      ⟨next, mid, ⟨rec, rfl, pa, eq⟩, same, lead⟩
  exact ⟨t, run, (takeException_events _ record _ _ before t ctx quiet _ taken).trans eqRegs.2.2.2⟩

end IsaWitness.ModelIface.Step.Export.UserPacEvents
end
