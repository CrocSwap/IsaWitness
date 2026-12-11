/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.FeatureHints.Defs
import all IsaWitness.Std.Forms.System.FeatureHints.Defs

@[expose] public section

/-! Fixed-word HINT forms with feature-gated completion. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System

namespace FeatureHints

def exec (f : Feature) (op : Option SystemHintOp) : BtiStep.ExecSpec Unit where
  prog _ := .test (fun s => featureAt s.regs f) (completion op) (.raise (fun _ => .Error_ExceptionTaken ()))
  reads := .field .FeatureImpl :: BtiStep.btiReads
  prog_reads _ := .test (fun _ _ h => FeatureGate.feature_agree f h (List.Mem.head _))
    (by cases op; exact .done; exact .call (fun _ _ _ => rfl) (fun _ => .done))
    (.raise (fun _ _ _ => rfl))
  bti_reads _ h := List.mem_cons_of_mem _ h

theorem exec_eq (f : Feature) (op : Option SystemHintOp) : BtiStep.ExecEq (model f op) (exec f op) := by
  intro x s _
  cases hf : featureAt s.regs f <;>
    simp only [model, FeatureGate.guard, exec, Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte,
      Prog.run_raise]
  · rfl
  · cases op with
    | none => rfl
    | some op => exact (System.callBody_run (fun _ => Call.userSys (.hint op)) x s).symm

end FeatureHints
namespace Chkfeat

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd503251f#32 &&& 0xffffffff#32 = 0xd503251f#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd503251f#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) : Binding (encode x) 98 (decode_chkfeat_aarch64_instrs_system_hints 0#3 5#4) := by
  constructor
  intro real _ pc s ready
  change (__DecodeA64 (real := real) pc 0xd503251f#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .FEAT_CHK (some .SystemHintOp_CHKFEAT)) form [4012] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set 98 s.regs }
  let t := bumpState 4012 pre
  change decode_chkfeat_aarch64_instrs_system_hints 0#3 5#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .FEAT_CHK (some .SystemHintOp_CHKFEAT) x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 (5#4 +++ 0#3) = 40#7 := rfl
  cases hf : featureAt t.regs .FEAT_CHK
  all_goals
    have before : featureAt pre.regs .FEAT_CHK = _ := hf
    have after : featureAt (bumpState 4012 pre).regs .FEAT_CHK = _ := hf
    simp (config := {decide := true}) only [decode_chkfeat_aarch64_instrs_system_hints, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, feature_run, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState 4012 pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec (FeatureHints.exec .FEAT_CHK (some .SystemHintOp_CHKFEAT)) [4012] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := FeatureGate.step decode_eq (FeatureHints.exec_eq _ _)

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .userSys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Chkfeat
namespace Esb

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd503221f#32 &&& 0xffffffff#32 = 0xd503221f#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd503221f#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) : Binding (encode x) 102 (decode_esb_aarch64_instrs_system_hints 0#3 2#4) := by
  constructor
  intro real _ pc s ready
  change (__DecodeA64 (real := real) pc 0xd503221f#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .FEAT_RAS (some .SystemHintOp_ESB)) form [4016] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set 102 s.regs }
  let t := bumpState 4016 pre
  change decode_esb_aarch64_instrs_system_hints 0#3 2#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .FEAT_RAS (some .SystemHintOp_ESB) x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 (2#4 +++ 0#3) = 16#7 := rfl
  cases hf : featureAt t.regs .FEAT_RAS
  all_goals
    have before : featureAt pre.regs .FEAT_RAS = _ := hf
    have after : featureAt (bumpState 4016 pre).regs .FEAT_RAS = _ := hf
    simp (config := {decide := true}) only [decode_esb_aarch64_instrs_system_hints, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, HaveRASExt, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState 4016 pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec (FeatureHints.exec .FEAT_RAS (some .SystemHintOp_ESB)) [4016] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := FeatureGate.step decode_eq (FeatureHints.exec_eq _ _)

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .userSys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Esb
namespace Clrbhb

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd50322df#32 &&& 0xffffffff#32 = 0xd50322df#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd50322df#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) : Binding (encode x) 99 (decode_clrbhb_aarch64_instrs_system_hints 6#3 2#4) := by
  constructor
  intro real _ pc s ready
  change (__DecodeA64 (real := real) pc 0xd50322df#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .FEAT_CLRBHB none) form [4013] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set 99 s.regs }
  let t := bumpState 4013 pre
  change decode_clrbhb_aarch64_instrs_system_hints 6#3 2#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .FEAT_CLRBHB none x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 (2#4 +++ 6#3) = 22#7 := rfl
  cases hf : featureAt t.regs .FEAT_CLRBHB
  all_goals
    have before : featureAt pre.regs .FEAT_CLRBHB = _ := hf
    have after : featureAt (bumpState 4013 pre).regs .FEAT_CLRBHB = _ := hf
    simp (config := {decide := true}) only [decode_clrbhb_aarch64_instrs_system_hints, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, HaveFeatCLRBHB, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState 4013 pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec (FeatureHints.exec .FEAT_CLRBHB none) [4013] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := FeatureGate.step decode_eq (FeatureHints.exec_eq _ _)

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Clrbhb
namespace Dgh

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd50320df#32 &&& 0xffffffff#32 = 0xd50320df#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd50320df#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) : Binding (encode x) 101 (decode_dgh_aarch64_instrs_system_hints 6#3 0#4) := by
  constructor
  intro real _ pc s ready
  change (__DecodeA64 (real := real) pc 0xd50320df#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .FEAT_DGH none) form [4015] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set 101 s.regs }
  let t := bumpState 4015 pre
  change decode_dgh_aarch64_instrs_system_hints 6#3 0#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .FEAT_DGH none x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 (0#4 +++ 6#3) = 6#7 := rfl
  cases hf : featureAt t.regs .FEAT_DGH
  all_goals
    have before : featureAt pre.regs .FEAT_DGH = _ := hf
    have after : featureAt (bumpState 4015 pre).regs .FEAT_DGH = _ := hf
    simp (config := {decide := true}) only [decode_dgh_aarch64_instrs_system_hints, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, HaveDGHExt, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState 4015 pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec (FeatureHints.exec .FEAT_DGH none) [4015] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := FeatureGate.step decode_eq (FeatureHints.exec_eq _ _)

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Dgh
namespace Psb

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd503223f#32 &&& 0xffffffff#32 = 0xd503223f#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd503223f#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) :
    RangedBinding (encode x) 104 106 (decode_psb_aarch64_instrs_system_hints 1#3 2#4) := by
  constructor
  intro real _ pc s skipEarlier ready
  change (__DecodeA64 (real := real) pc 0xd503223f#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, skipEarlier, ready]
  all_goals rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .FEAT_SPE none) form [4020] := by
  intro real _ x pc s ready
  have skipped : (Register.SEE.get s.regs <b 104) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe 104 rfl))
  rw [(binding x).dispatch real pc s skipped (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set 106 s.regs }
  let t := bumpState 4020 pre
  change decode_psb_aarch64_instrs_system_hints 1#3 2#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .FEAT_SPE none x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 (2#4 +++ 1#3) = 17#7 := rfl
  cases hf : featureAt t.regs .FEAT_SPE
  all_goals
    have before : featureAt pre.regs .FEAT_SPE = _ := hf
    have after : featureAt (bumpState 4020 pre).regs .FEAT_SPE = _ := hf
    simp (config := {decide := true}) only [decode_psb_aarch64_instrs_system_hints, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, HaveStatisticalProfiling, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState 4020 pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  RangedBtiStep.spec (FeatureHints.exec .FEAT_SPE none) [4020] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) 104 (by decide) rfl

theorem step : StepTheorem spec := RangedBtiStep.spec_step decode_eq (FeatureHints.exec_eq _ _)

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Psb
namespace Tsb

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd503225f#32 &&& 0xffffffff#32 = 0xd503225f#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd503225f#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) :
    RangedBinding (encode x) 104 109 (decode_tsb_aarch64_instrs_system_hints 2#3 2#4) := by
  constructor
  intro real _ pc s skipEarlier ready
  change (__DecodeA64 (real := real) pc 0xd503225f#32 : SailM Unit) s = _
  rw [__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  rw [__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
    BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure,
    pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, skipEarlier, ready]
  all_goals rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode (FeatureHints.model .FEAT_TRF none) form [4023] := by
  intro real _ x pc s ready
  have skipped : (Register.SEE.get s.regs <b 104) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe 104 rfl))
  rw [(binding x).dispatch real pc s skipped (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set 109 s.regs }
  let t := bumpState 4023 pre
  change decode_tsb_aarch64_instrs_system_hints 2#3 2#4 pre =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => FeatureHints.model .FEAT_TRF none x) t
  rw [FeatureHints.model, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have bits : BitVec.setWidth 7 (2#4 +++ 2#3) = 18#7 := rfl
  cases hf : featureAt t.regs .FEAT_TRF
  all_goals
    have before : featureAt pre.regs .FEAT_TRF = _ := hf
    have after : featureAt (bumpState 4023 pre).regs .FEAT_TRF = _ := hf
    simp (config := {decide := true}) only [decode_tsb_aarch64_instrs_system_hints, undefined_SystemHintOp,
      internal_pick_at, PreSail.internal_pick_at, occLabel_run, PreSail.chooseAt, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      BitVec.reduceBEq, feature_run, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, HaveSelfHostedTrace, bits, hf, before, after]
    unfold t at *
    cases heod : __ArmCertEndOfDecode () (bumpState 4023 pre) <;>
      simp only [heod, EStateM.bind, EndOfInstruction, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] <;> rfl

noncomputable def spec : FormSpec form :=
  RangedBtiStep.spec (FeatureHints.exec .FEAT_TRF none) [4023] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) 104 (by decide) rfl

theorem step : StepTheorem spec := RangedBtiStep.spec_step decode_eq (FeatureHints.exec_eq _ _)

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Tsb

end IsaWitness.Std.Forms.System
