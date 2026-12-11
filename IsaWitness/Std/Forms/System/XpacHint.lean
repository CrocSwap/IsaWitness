/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.IntegerPac.RegisterPac
public import IsaWitness.Std.Kit.RangedBtiStep
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.XpacHint.Defs
import all IsaWitness.Std.Forms.System.XpacHint.Defs

@[expose] public section

/-! XPACLRI on the SEE retry route. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System
namespace XpacHint

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd50320ff#32 &&& 0xffffffff#32 = 0xd50320ff#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd50320ff#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) :
    RangedBinding (encode x) 104 1033 (decode_xpac_aarch64_instrs_integer_pac_strip_hint ()) := by
  constructor
  intro real _ pc s skipEarlier ready
  change (__DecodeA64 (real := real) pc 0xd50320ff#32 : SailM Unit) s = _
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

open IsaWitness.Std.Forms.IntegerPac.RegisterPac
open IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)

def resultProg : Prog :=
  output 30#5 30#5 31#5 false (fun ptr _ => .strip ptr false)

def exec : BtiStep.ExecSpec Unit where
  prog := fun _ => .test (fun s => featureAt s.regs .FEAT_PAuth) resultProg .done
  reads := PacHint.reads
  prog_reads _ :=
    .test (fun _ _ h => FeatureGate.feature_agree .FEAT_PAuth h (List.Mem.head _))
      (output_reads _ _ _ _ _) .done
  bti_reads := btiReads

private theorem exec_eq :
    BtiStep.ExecEq (fun _ : Unit => execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false) exec := by
  intro _ s _
  have read : X_read (↑(30 : Nat)) 64 s = .ok (rd64 30#5 s.regs) s :=
    Regs.x_read64_total_spec 30 s (by decide)
  cases h : featureAt s.regs .FEAT_PAuth <;>
    simp only [execute_aarch64_instrs_integer_pac_strip_dp_1src, HavePACExt, feature_run, h,
      exec, resultProg, output, Bool.false_eq_true, ↓reduceIte, Prog.run_test, Prog.run_peek,
      Prog.run_call, Call.run, PacOp.run, setX, Prog.run_setRegs, Prog.run_done, Bind.bind, EStateM.bind,
      read, write_run, Pure.pure, EStateM.pure]
  have write (v : BitVec 64) (t : State) :
      X_set (↑(30 : Nat)) 64 v t = .ok () { t with regs := AddSubShift.writeX64 30#5 v t.regs } :=
    write_run 30#5 v t
  simp only [write]
  cases Strip (rd64 30#5 s.regs) false s <;> rfl

private theorem decode_eq :
    RangedBtiStep.DecodeEq encode (fun _ : Unit => execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false) form [] := by
  intro real _ x pc s ready
  have skipped : (Register.SEE.get s.regs <b 104) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe 104 rfl))
  rw [(binding x).dispatch real pc s skipped (BtiStep.ready_see form s ready)]
  rfl

noncomputable def spec : FormSpec form :=
  RangedBtiStep.spec exec [] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) 104 (by decide) rfl

theorem step : StepTheorem spec := RangedBtiStep.spec_step decode_eq exec_eq

private theorem body_effects (bti : Bool) (real : Type) [SailReal real] (x : Unit) :
    PacHint.EffectsOf ((if bti then BtiStep.caseOn exec 1033 [] else BtiStep.caseOff exec 1033 []).prog real x) := by
  have tail : PacHint.EffectsOf (exec.prog x) :=
    .test (output_effects _ _ _ _ _) .done
  have see : ∀ l ∈ ([.bInt .SEE] : List Loc), l ∈ PacHint.writes := by
    simp [PacHint.writes]
  have branch : CallKind.branchTargetException ∈ PacHint.calls := by decide
  cases bti
  · exact .setRegs see tail
  · exact .setRegs see (.test (.call (fun _ => branch) fun _ => tail) tail)

theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : PacHint.EffectsOf (c.prog real x) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact body_effects false real x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact body_effects true real x
  cases hc

noncomputable def effects : FormEffects spec where
  writes := PacHint.writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := PacHint.calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := []
  choices_ok c hc real _ x := (case_effects c hc real x).choices
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end XpacHint
end IsaWitness.Std.Forms.System
end
