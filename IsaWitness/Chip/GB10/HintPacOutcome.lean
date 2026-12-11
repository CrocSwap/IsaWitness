/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.HintWaitLiveness
public import IsaWitness.Chip.GB10.PacVheWalk
import IsaWitness.Chip.GB10.PacExceptionLiveness
import all IsaWitness.Chip.GB10.PacHintArithmetic
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacSigningControl
import all IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Kit.ReadyBtiStep
import IsaWitness.Std.Arch.SysTableRows
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public import IsaWitness.Chip.GB10.HintDecodeLiveness
public import IsaWitness.Chip.GB10.MsrImmediateOutcome
public import IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.PacSigningOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.HintCycleReady
import all IsaWitness.Chip.GB10.HintDecodeLiveness
import all IsaWitness.Chip.GB10.MsrImmediateOutcome
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Arch.SysTableRows
public section

/-! The actual HINT aliases on the signed GB10 VHE profile. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Forms.System IsaWitness.Std.Exception
open IsaWitness.Chip IsaWitness.Chip.GB10


namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

private theorem hintPac_sign_ready (keyA : Bool) {s : State} (ctx : HintPacContext s) (phase : CycleExecReady s) (x y : BitVec 64) :
    MemoryBodyOutcome CycleExecReady (pacEL0Key keyA x y s) := by
  refine pacEL0Key_ready keyA x y s ctx.config (vheHostAt ctx.shape) phase ?_ ?_
  · intro key t same
    have ready := hintPacContext_regs same ctx
    have host := vheHostAt ready.shape
    have regime : RegsVheRegime t.regs := by
      intro u stable
      have uCtx := hintPacContext_regs stable ready
      obtain ⟨v, ran, regs⟩ := gb10_translationRegime_vhe u uCtx.user uCtx.nonSecure
        (vheHostAt uCtx.shape)
      exact ⟨v, ran, regs.trans stable⟩
    have matched := matchesChip_of_full ready.shape.hardware.full
    obtain ⟨out, final, signed, kept⟩ := addPACInstr_returns_frame x y key t ready.config host regime (hintPac_bottom ready)
      (featureAt_of_commonFeature matched (by decide)) (featureAt_of_commonFeature matched (by decide))
      (featureAt_of_commonFeature matched (by decide)) (featureAt_of_commonFeature matched (by decide))
      (featureAt_of_commonFeature matched (by decide))
    exact ⟨out, final, signed, cycleExecReady_rcFrame kept (Decode.cycleExecReady_sameRegs same phase)⟩
  · intro t same enabled
    have ready := hintPacContext_regs same ctx
    obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, kept, routed⟩ :=
      pacTrap_handoff EL3 t ready.user.el0 (by decide) enabled
    obtain ⟨final, taken, ended⟩ := gb10_routedEntry_outcome EL3 record t before kept
      (Decode.cycleExecReady_sameRegs same phase) ready.encoding ready.shape.hardware.full (.inr (.inr rfl))
      (fun eq => by contradiction) ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    exact ⟨final, routed.trans taken, ended⟩

private theorem pacInstruction_ready (keyA : Bool) (d n : BitVec 5) (sp : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s)
    (compute : ∀ x y, MemoryBodyOutcome CycleExecReady (pacEL0Key keyA x y s)) :
    MemoryBodyOutcome CycleExecReady (pacInstruction keyA d n sp s) := by
  let x := if d.toNat = 31 then 0#64 else s.regs.gpr[d.toNat]?.getD 0
  let ordinary := if n.toNat = 31 then 0#64 else s.regs.gpr[n.toNat]?.getD 0
  let y := if sp then s.regs.SP_EL0 else ordinary
  have rdD : X_read d.toNat 64 s = .ok x s := by
    have h := Regs.x_read64_total_spec d.toNat s d.isLt
    exact h
  have rdN : X_read n.toNat 64 s = .ok ordinary s := by
    have h := Regs.x_read64_total_spec n.toNat s n.isLt
    exact h
  have rdSp := Regs.sp_read_el0 s cfg.el0
  have after : MemoryBodyOutcome CycleExecReady ((pacEL0Key keyA x y >>= fun value => X_set d.toNat 64 value) s) := by
    rcases compute x y with ⟨v, t, computed, live⟩ | ⟨t, taken, ended⟩
    · exact .inl ⟨(), _, by simp only [bind, EStateM.bind, computed]; exact SysTable.xSetSpec d v t,
        cycleExecReady_writeX64 t live d v⟩
    · exact .inr ⟨t, by simp only [bind, EStateM.bind, taken], ended⟩
  cases present : featureAt s.regs .FEAT_PAuth
  · refine .inl ⟨(), s, ?_, phase⟩
    cases keyA <;>
      simp only [pacInstruction, execute_aarch64_instrs_integer_pac_pacia_dp_1src,
        execute_aarch64_instrs_integer_pac_pacib_dp_1src, HavePACExt, feature_run,
        present, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
  · apply Eq.mpr (congrArg (MemoryBodyOutcome CycleExecReady) ?_) after
    cases keyA <;> cases sp <;>
      simp only [pacInstruction, pacEL0Key, execute_aarch64_instrs_integer_pac_pacia_dp_1src,
        execute_aarch64_instrs_integer_pac_pacib_dp_1src, HavePACExt, feature_run, present,
        rdD, rdN, rdSp, y, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind]

private theorem pacSpDecode_ready (keyA : Bool) (s : State)
    (ctx : HintPacContext s) (phase : CycleExecReady s) :
    MemoryDecodeOutcome CycleExecReady (pacSpDecode keyA s) := by
  let cfg := ctx.config
  let tailRun (t : State) := (__ArmCertEndOfDecode () >>= fun _ => pacInstruction keyA 30#5 0#5 true) t
  have tail (t : State) (reached : pacSpReady s t) : MemoryDecodeOutcome CycleExecReady (tailRun t) := by
    have next := hintPacContext_sp ctx reached
    have live : CycleExecReady t := by
      rcases reached with same | ⟨bit, same⟩
      · exact Decode.cycleExecReady_sameRegs same phase
      · exact Decode.cycleExecReady_sameRegs same (cycleExecReady_BTypeCompatible s bit phase)
    exact afterEod_ready _ t live next.encoding next.shape.hardware.full
      (.inl (pacInstruction_ready keyA _ _ _ t next.config live (hintPac_sign_ready keyA next live)))
  have aWord : BitVec.setWidth 7 (3#4 +++ 1#3) = 25#7 := rfl
  have bWord : BitVec.setWidth 7 (3#4 +++ 3#3) = 27#7 := rfl
  cases bti : featureAt s.regs .FEAT_BTI
  · have same : pacSpDecode keyA s = tailRun s := by
      cases keyA <;>
        simp only [pacSpDecode, decode_pacia_aarch64_instrs_integer_pac_pacia_hint,
          decode_pacib_aarch64_instrs_integer_pac_pacib_hint, tailRun, pacInstruction, HaveBTIExt,
          feature_run, bti, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
          aWord, bWord, ArmFull.assert, PreSail.assert] <;> rfl
    rw [same]
    exact (tail s (Or.inl rfl))
  · obtain ⟨flag, t, compat, stable⟩ := pacSpCompatible_runs s cfg
    let after := {t with regs := Register.BTypeCompatible.set flag t.regs}
    have set : SetBTypeCompatible flag t = .ok () after := rfl
    have same : pacSpDecode keyA s = tailRun after := by
      cases keyA <;>
        simp only [pacSpDecode, decode_pacia_aarch64_instrs_integer_pac_pacia_hint,
          decode_pacib_aarch64_instrs_integer_pac_pacib_hint, tailRun, pacInstruction, HaveBTIExt,
          feature_run, bti, compat, set, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
          aWord, bWord, ArmFull.assert, PreSail.assert] <;> rfl
    rw [same]
    exact (tail after (Or.inr ⟨flag, congrArg (Register.BTypeCompatible.set flag) stable⟩))

private theorem stripHintExecute_ready (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (bottom : RegsBottom48 s.regs) (phase : CycleExecReady s) :
    MemoryBodyOutcome CycleExecReady (execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false s) := by
  let x := s.regs.gpr[30]!
  have rd : X_read ((30 : Nat) : Int) 64 s = .ok x s := Regs.x_read64_total_spec 30 s (by decide)
  cases enabled : featureAt s.regs .FEAT_PAuth
  · refine .inl ⟨(), s, ?_, phase⟩
    simp only [execute_aarch64_instrs_integer_pac_strip_dp_1src, HavePACExt, feature_run, enabled,
        Bind.bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  · obtain ⟨value, t, out, same⟩ := stripInstr_returns x s cfg bottom
    have wr := Regs.x_write64_total_spec 30 value t (by decide)
    let final := if (30 : Nat) = 31 then t else {t with regs := {t.regs with gpr := t.regs.gpr.setIfInBounds 30 value}}
    have actual : execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false s = .ok () final := by
      simp only [execute_aarch64_instrs_integer_pac_strip_dp_1src, HavePACExt, feature_run, enabled,
        Bind.bind, EStateM.bind, ↓reduceIte]
      rw [rd]
      dsimp only
      rw [out]
      dsimp only
      exact wr
    exact .inl ⟨(), final, actual, cycleExecReady_writeX64 t (Decode.cycleExecReady_sameRegs same phase) 30#5 value⟩

private theorem hintPacRetry_ready {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ctx : HintPacContext s) (phase : CycleExecReady s) (name : String) (selected : Hint.kind x.CRm x.op2 = .see name) :
    MemoryDecodeOutcome CycleExecReady (ExecuteA64 (real := real) (Hint.encode x) (hintRetryState s)) := by
  let t := hintRetryState s
  have cfg : HintPacContext t := by
    change HintPacContext (hintRetryState s)
    rw [hintRetryState_eq]
    let base := {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
    exact hintPacContext_regs (s := base) (t := bumpState 4018 base) rfl
      (hintPacContext_setSEE s ctx Hint.form.seeIndex)
  have covers := hintKind_see_fields x.CRm x.op2 name selected
  have retryPhase : CycleExecReady t := Decode.cycleExecReady_sameRegs (s := {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}) (t := t) rfl (cycleExecReady_see s Hint.form.seeIndex phase)
  have after (see : Int) := cycleExecReady_see t see retryPhase
  have represent (crm : BitVec 4) (op : BitVec 3) (hcrm : x.CRm = crm) (hop : x.op2 = op) :
      Hint.encode x = Hint.raw crm op := by simp only [Hint.encode, hcrm, hop]
  rcases covers with hp | hp | hp | hp | hp | hp | hp
  · rw [represent 0#4 7#3 hp.1 hp.2, retry_xpaclri (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 1033 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 1033
    exact afterEod_ready _ u (after 1033) next.encoding next.shape.hardware.full
      (.inl (stripHintExecute_ready u next.config (hintPac_bottom next) (after 1033)))
  · rw [represent 1#4 0#3 hp.1 hp.2, retry_pacia1716 (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 712 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 712
    exact afterEod_ready _ u (after 712) next.encoding next.shape.hardware.full
      (.inl (pacInstruction_ready true 17#5 16#5 false u next.config (after 712) (hintPac_sign_ready _ next (after 712))))
  · rw [represent 1#4 2#3 hp.1 hp.2, retry_pacib1716 (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 714 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 714
    exact afterEod_ready _ u (after 714) next.encoding next.shape.hardware.full
      (.inl (pacInstruction_ready false 17#5 16#5 false u next.config (after 714) (hintPac_sign_ready _ next (after 714))))
  · rw [represent 3#4 0#3 hp.1 hp.2, retry_paciaz (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 712 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 712
    exact afterEod_ready _ u (after 712) next.encoding next.shape.hardware.full
      (.inl (pacInstruction_ready true 30#5 31#5 false u next.config (after 712) (hintPac_sign_ready _ next (after 712))))
  · rw [represent 3#4 1#3 hp.1 hp.2, retry_paciasp (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 712 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 712
    exact pacSpDecode_ready true u next (after 712)
  · rw [represent 3#4 2#3 hp.1 hp.2, retry_pacibz (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 714 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 714
    exact afterEod_ready _ u (after 714) next.encoding next.shape.hardware.full
      (.inl (pacInstruction_ready false 30#5 31#5 false u next.config (after 714) (hintPac_sign_ready _ next (after 714))))
  · rw [represent 3#4 3#3 hp.1 hp.2, retry_pacibsp (real := real) s ctx.live]
    let u := {t with regs := Register.SEE.set 714 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 714
    exact pacSpDecode_ready false u next (after 714)


theorem gb10_hintRetry_ready {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (name : String) (selected : Hint.kind x.CRm x.op2 = .see name) :
    MemoryDecodeOutcome CycleExecReady (ExecuteA64 (real := real) (Hint.encode x) (hintRetryState s)) := by
  obtain ⟨step, nonSecure⟩ := (cycleExecReady_iff s).1 phase
  exact hintPacRetry_ready x s ⟨⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
    ready.implementationParameters⟩, step.user, haltedAt_of_off step.off,
    catchQuiet_of_off s s step.off ⟨rfl, rfl, rfl, rfl⟩, encoding, shape, t1sz, nonSecure⟩ phase name selected

end IsaWitness.Chip.GB10
end
