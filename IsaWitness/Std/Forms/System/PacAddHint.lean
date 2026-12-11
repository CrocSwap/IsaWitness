/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.IntegerPac.Pacia
public import IsaWitness.Std.Forms.IntegerPac.Pacib
public import IsaWitness.Std.Kit.LoadStore.Reads
public import IsaWitness.Std.Kit.BtiEffects

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.IntegerPac.RegisterPac
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.LdstKit IsaWitness.Std.Regime
open IsaWitness.Std.BtiStep (btiReads)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.PacAddHint

/-- Sail computes PACIxSP compatibility before checking end of decode. The
unused draws still advance the occurrence map. -/
def prepareSP (rest : Prog) : Prog :=
  let commit := fun compatible =>
    .setRegs (fun _ => Register.BTypeCompatible.set compatible) [.field .BTypeCompatible]
      (fun _ _ => rfl) rest
  .bump 1346 <| .test (fun s => s.regs.PSTATE.BTYPE == 3#2)
    (.skip (fun r => regime0Sites r ++ [667]) <|
      .peek (fun r => (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (sctlr0 r) 35]) == 0#1)) commit)
    (.peek (fun r => (r.PSTATE.BTYPE == 1#2) || (r.PSTATE.BTYPE == 2#2)) commit)

/-- The HINT encoding is a no-op when pointer authentication is unavailable. -/
def executeProg (op : BitVec 64 → BitVec 64 → PacOp) (mode : PacHint.Mode) : Prog :=
  let d : BitVec 5 := BitVec.ofNat 5 (PacHint.destination mode).val
  .test (fun s => featureAt s.regs .FEAT_PAuth)
    (output d d (PacHint.source mode) (PacHint.stack mode) op) .done

def program (op : BitVec 64 → BitVec 64 → PacOp) (bti : Bool) (mode : Option PacHint.Mode) : Prog :=
  mode.elim (.raise (fun _ => .Error_See "HINT")) fun m =>
    let tail := EodCases.eodW bti (executeProg op m)
    if bti && PacHint.stack m then prepareSP tail else tail

private theorem execute_reads (op : BitVec 64 → BitVec 64 → PacOp) (mode : PacHint.Mode) :
    (executeProg op mode).Reads ldstReads := by
  have gprs {r r' : Regs} (h : Agree ldstReads r r') : Agree AddSubShift.readsList r r' := by
    intro l hl
    exact h l (List.mem_append_left _ hl)
  let d : BitVec 5 := BitVec.ofNat 5 (PacHint.destination mode).val
  refine .test (fun s t h => ?_) ?_ .done
  · exact FeatureGate.feature_agree .FEAT_PAuth h (sys_mem (by decide : Loc.field .FeatureImpl ∈ sysReads))
  change (output d d (PacHint.source mode) (PacHint.stack mode) op).Reads ldstReads
  apply Prog.Reads.peek
  · intro _ _ h
    exact AddSubShift.rd64_agree _ (gprs h)
  · intro ptr
    apply Prog.Reads.peek
    · intro r r' h
      simp only [(sysEq_of_agree h).sp, AddSubShift.rd64_agree _ (gprs h)]
    · intro modifier
      refine .call (fun _ _ _ => rfl) fun v => .setRegs ?_ .done
      intro _ _ r r' _ _ l hl
      unfold xFp at hl
      split at hl
      · rename_i hr
        have active : d.toNat ≠ 31 := by omega
        obtain rfl := List.mem_singleton.mp hl
        simp [Loc.copy, AddSubShift.writeX64, active, AddSubShift.set_after]
      · cases hl

theorem program_reads (op : BitVec 64 → BitVec 64 → PacOp) (bti : Bool) (mode : Option PacHint.Mode) :
    (program op bti mode).Reads ldstReads := by
  cases mode with
  | none => exact .raise (fun _ _ _ => rfl)
  | some m =>
    have tail : (EodCases.eodW bti (executeProg op m)).Reads ldstReads :=
      EodCases.eodW_reads (fun _ h => bti_mem h) bti <|
        execute_reads op m
    change (if bti && PacHint.stack m then prepareSP _ else _).Reads ldstReads
    split
    · refine .bump (.test ?_ (.skip ?_ (.peek ?_ ?_)) (.peek ?_ ?_))
      · intro s t h
        rw [agree_BTYPE h (bti_mem (by decide))]
      · intro r r' h
        rw [regime0Sites_agree (sysEq_of_agree h)]
      · intro r r' h
        rw [sctlr0_agree (sysEq_of_agree h)]
      · intro v
        refine .setRegs ?_ tail
        intro s t r r' _ _ l hl
        rw [List.mem_singleton] at hl
        subst l
        rfl
      · intro r r' h
        rw [agree_BTYPE h (bti_mem (by decide))]
      · intro v
        refine .setRegs ?_ tail
        intro s t r r' _ _ l hl
        rw [List.mem_singleton] at hl
        subst l
        rfl
    · exact tail

private theorem compatible_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    BTypeCompatible_PACIXSP () s =
      if s.regs.PSTATE.BTYPE == 3#2 then
        .ok ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access (sctlr0 s.regs) 35]) == 0#1)) (skipState (regime0Sites s.regs ++ [667]) (bumpState 1346 s))
      else .ok ((s.regs.PSTATE.BTYPE == 1#2) || (s.regs.PSTATE.BTYPE == 2#2)) (bumpState 1346 s) := by
  unfold BTypeCompatible_PACIXSP
  refine (bind_okS (s' := bumpState 1346 s)
    (a := oracleChoiceSource.chooseAt .int (nextLabel 1346 s) s.choiceState) ?_).trans ?_
  · simp only [bind, EStateM.bind, occLabel_run, undefined_int_at, PreSail.undefined_int_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
    rfl
  have pstate (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl
  rcases bit2_cases s.regs.PSTATE.BTYPE with h | h | h | h <;>
    simp only [bind, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate, pure, EStateM.pure, bump_regs,
      h, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or]
  all_goals try rfl
  have read := sctlr1_run (bumpState 1346 s) cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have el : (s.regs.PSTATE.EL == EL0) = true := by
    rw [cfg.el0]
    decide
  rw [read, skipState_append, el]
  simp only [skipState, List.foldl_cons, List.foldl_nil, cfg.el0, EL0, BitVec.reduceBEq, ↓reduceIte, bump_regs]
  rfl

theorem prepareSP_run (rest : Prog) (m : SailM Unit) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ t : State, t.regs.PSTATE = s.regs.PSTATE →
      t.regs.FeatureImpl = s.regs.FeatureImpl → m t = rest.run t) :
    (do let compatible ← BTypeCompatible_PACIXSP (); SetBTypeCompatible compatible; m) s =
      (prepareSP rest).run s := by
  let bumped := bumpState 1346 s
  let afterRegime := skipState (regime0Sites s.regs ++ [667]) bumped
  have sameRegs : afterRegime.regs = s.regs := by
    simp only [afterRegime, bumped, skipState_regs, bump_regs]
  simp only [bind, EStateM.bind, compatible_run s cfg, prepareSP, Prog.run_bump, Prog.run_test, bump_regs]
  by_cases h : (s.regs.PSTATE.BTYPE == 3#2) = true
  · simp only [ite_eq_left h, SetBTypeCompatible, PreSail.writeReg_apply, Prog.run_skip, bump_regs]
    change m { afterRegime with regs := Register.BTypeCompatible.set _ afterRegime.regs } =
      (Prog.peek (fun r => BitVec.setWidth 1 (BitVec.join1 [BitVec.access (sctlr0 r) 35]) == 0#1)
        (fun v => .setRegs (fun _ => Register.BTypeCompatible.set v) [.field .BTypeCompatible]
          (fun _ _ => rfl) rest)).run afterRegime
    let compatibility := fun (r : Regs) =>
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (sctlr0 r) 35]) == 0#1
    let successor := fun v : Bool =>
      { afterRegime with regs := Register.BTypeCompatible.set v afterRegime.regs }
    have values : compatibility s.regs = compatibility afterRegime.regs :=
      congrArg compatibility sameRegs.symm
    have samePState : (successor (compatibility s.regs)).regs.PSTATE = afterRegime.regs.PSTATE := rfl
    have sameFeatures : (successor (compatibility s.regs)).regs.FeatureImpl = afterRegime.regs.FeatureImpl := rfl
    have continuation : m (successor (compatibility s.regs)) =
        rest.run (successor (compatibility s.regs)) :=
      next _ (samePState.trans (congrArg (fun r : Regs => r.PSTATE) sameRegs))
        (sameFeatures.trans (congrArg (fun r : Regs => r.FeatureImpl) sameRegs))
    refine continuation.trans ((congrArg (fun v => rest.run (successor v)) values).trans ?_)
    exact (Prog.run_peek compatibility
      (fun v => .setRegs (fun _ => Register.BTypeCompatible.set v) [.field .BTypeCompatible]
        (fun _ _ => rfl) rest) afterRegime).symm
  · simp only [ite_eq_right h, SetBTypeCompatible, PreSail.writeReg_apply,
      Prog.run_peek, Prog.run_setRegs, bump_regs]
    exact next _ rfl rfl

private theorem execute_run (keyA : Bool) (mode : PacHint.Mode) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) :
    (if keyA then execute_aarch64_instrs_integer_pac_pacia_dp_1src
      (PacHint.destination mode).val (PacHint.source mode).toNat (PacHint.stack mode)
    else execute_aarch64_instrs_integer_pac_pacib_dp_1src
      (PacHint.destination mode).val (PacHint.source mode).toNat (PacHint.stack mode)) s =
    (executeProg (if keyA then IntegerPac.Pacia.operation else IntegerPac.Pacib.operation) mode).run s := by
  let d := PacHint.destination mode
  let dst : BitVec 5 := BitVec.ofNat 5 d.val
  let src := PacHint.source mode
  have d5 : dst.toNat = d.val := Nat.mod_eq_of_lt (Nat.lt_trans d.isLt (by decide))
  have dRead : X_read (d.val : Int) 64 s = .ok (rd64 dst s.regs) s := by
    rw [← d5]
    exact Regs.x_read64_total_spec dst.toNat s dst.isLt
  have mRead : X_read (src.toNat : Int) 64 s = .ok (rd64 src s.regs) s :=
    Regs.x_read64_total_spec src.toNat s src.isLt
  have spRead := Regs.sp_read_el0 s el0
  have write (v : BitVec 64) (t : State) :
      X_set (d.val : Int) 64 v t = .ok () { t with regs := AddSubShift.writeX64 dst v t.regs } := by
    simpa only [d5] using write_run dst v t
  change (if keyA then execute_aarch64_instrs_integer_pac_pacia_dp_1src d.val src.toNat (PacHint.stack mode)
    else execute_aarch64_instrs_integer_pac_pacib_dp_1src d.val src.toNat (PacHint.stack mode)) s = _
  cases enabled : featureAt s.regs .FEAT_PAuth
  · cases keyA <;> simp only [executeProg, execute_aarch64_instrs_integer_pac_pacia_dp_1src,
      execute_aarch64_instrs_integer_pac_pacib_dp_1src, HavePACExt, feature_run, enabled,
      Bool.false_eq_true, ↓reduceIte, Prog.run_test, Prog.run_done, Bind.bind, EStateM.bind,
      pure, EStateM.pure]
  · cases stack : PacHint.stack mode <;> cases keyA <;>
      simp only [executeProg, execute_aarch64_instrs_integer_pac_pacia_dp_1src,
        execute_aarch64_instrs_integer_pac_pacib_dp_1src, HavePACExt, feature_run, enabled,
        Bool.false_eq_true, ↓reduceIte, stack, Prog.run_test, Prog.run_peek, Prog.run_call,
        Call.run, PacOp.run, output, IntegerPac.Pacia.operation, IntegerPac.Pacib.operation, setX,
        Prog.run_setRegs, Prog.run_done, Bind.bind, EStateM.bind, dRead, mRead, spRead, write, src, dst, d]
    all_goals
      first
      | cases AddPACIA (rd64 dst s.regs) (rd64 src s.regs) s <;> rfl
      | cases AddPACIB (rd64 dst s.regs) (rd64 src s.regs) s <;> rfl
      | cases AddPACIA (rd64 dst s.regs) s.regs.SP_EL0 s <;> rfl
      | cases AddPACIB (rd64 dst s.regs) s.regs.SP_EL0 s <;> rfl

theorem hint_run (keyA bti : Bool) (mode : PacHint.Mode) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hb : featureAt s.regs .FEAT_BTI = bti)
    (decode : SailM Unit)
    (same :
      let execute := if keyA then
        execute_aarch64_instrs_integer_pac_pacia_dp_1src
          (PacHint.destination mode).val (PacHint.source mode).toNat (PacHint.stack mode)
        else execute_aarch64_instrs_integer_pac_pacib_dp_1src
          (PacHint.destination mode).val (PacHint.source mode).toNat (PacHint.stack mode)
      let endAndExecute := EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execute)
      decode s = if bti && PacHint.stack mode then
        (do let compatible ← BTypeCompatible_PACIXSP (); SetBTypeCompatible compatible; endAndExecute) s
        else endAndExecute s) :
    decode s = (program (if keyA then IntegerPac.Pacia.operation else IntegerPac.Pacib.operation)
      bti (some mode)).run s := by
  rw [same]
  simp only [program, Option.elim]
  split
  · apply prepareSP_run _ _ s cfg
    intro t pstate features
    exact EodCases.eod_bind bti _ _ t
      (by simpa only [featureAt, features] using hb)
      (by simpa only [pstate] using cfg.aarch64)
      (by simpa only [featureAt, features] using cfg.aa64el0)
      (execute_run keyA mode t (by simpa only [pstate] using cfg.el0))
  · exact EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 (execute_run keyA mode s cfg.el0)

theorem rangedSat {F : Type} (f : Form) (idx : 104 < f.seeIndex)
    (floor : f.seeFloor = some 104) (p : Bool → F → Prog) :
    ∀ c ∈ EodCases.cases p f.seeIndex [], ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  have one (bti : Bool) :
      ∃ s : State, UserReady f s ∧ (EodCases.caseB p f.seeIndex [] bti).ctx.Holds s.regs := by
    refine ⟨RangedBtiStep.floorState 104 bti, RangedBtiStep.floorState_ready f 104 idx floor bti, ?_⟩
    intro atom h
    rcases List.mem_singleton.mp h with rfl
    simp [Atom.holds, RangedBtiStep.floorState_bti]
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one false
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one true
  cases hc

open ScalarFP (ProgramEffects)

theorem program_effects (op : BitVec 64 → BitVec 64 → PacOp) (bti : Bool) (mode : Option PacHint.Mode) :
    ProgramEffects (.field .BTypeCompatible :: PacHint.writes) PacHint.calls [] (program op bti mode) := by
  cases mode with
  | none => exact .raise _
  | some m =>
    have tail : PacHint.EffectsOf (executeProg op m) := .test (output_effects _ _ _ _ _) .done
    have eod := eod_effects bti tail
    have wide : ProgramEffects (.field .BTypeCompatible :: PacHint.writes) PacHint.calls []
        (EodCases.eodW bti (executeProg op m)) :=
      ⟨BtiStep.writes_mono (fun _ => List.mem_cons_of_mem _) eod.writes, eod.calls, eod.choices⟩
    have member : ∀ l ∈ ([.field .BTypeCompatible] : List Loc), l ∈ .field .BTypeCompatible :: PacHint.writes := by
      simp
    change ProgramEffects _ _ _ (if bti && PacHint.stack m then prepareSP _ else _)
    split
    · exact .bump (.test
        ⟨.skip (.peek fun _ => .setRegs member wide.writes), .skip (.peek fun _ => .setRegs wide.calls),
          .skip (.peek fun _ => .setRegs wide.choices)⟩
        (.peek fun _ => .setRegs member wide))
    · exact wide

theorem casesEffects {F : Type} {p : Bool → F → Prog} {see : Int}
    (tail : ∀ bti x, ProgramEffects (.field .BTypeCompatible :: PacHint.writes) PacHint.calls [] (p bti x)) :
    ∀ c ∈ EodCases.cases p see [], ∀ (real : Type) [SailReal real] (x : F),
      ProgramEffects (.field .BTypeCompatible :: PacHint.writes) PacHint.calls [] (c.prog real x) := by
  have one (bti : Bool) (real : Type) [SailReal real] (x : F) :
      ProgramEffects (.field .BTypeCompatible :: PacHint.writes) PacHint.calls []
        ((EodCases.caseB p see [] bti).prog real x) := by
    refine .setRegs ?_ (tail bti x)
    intro l h
    rcases List.mem_singleton.mp h with rfl
    simp [PacHint.writes]
  intro c hc real _ x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one false real x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one true real x
  cases hc

end IsaWitness.Std.Forms.System.PacAddHint
end
