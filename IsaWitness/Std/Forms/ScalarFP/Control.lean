/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Control.Defs
import all IsaWitness.Std.Forms.ScalarFP.Control.Defs
public import IsaWitness.Std.Kit.VectorResult

@[expose] public section

/-! Common scalar FP operand widths, FPCR read, and merging effects. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.ScalarFP

theorem Format.legal (f : Format) : SimdReg.Width f.bits := by
  cases f <;> simp [Format.bits, SimdReg.Width]

theorem Format.fits (f : Format) : f.bits ≤ 128 := by
  cases f <;> decide

theorem format_run (ftype : BitVec 2) (body : Format → SailM Unit) (program : Format → Prog)
    (s : State) (same : ∀ f, body f s = (program f).run s) :
    formatModel ftype body s = (formatProgram ftype program).run s := by
  cases h : Format.select ftype
  · simp only [formatModel, formatProgram, h, Prog.run_raise]
    rfl
  · rename_i f
    cases f
    · cases hf : featureAt s.regs .FEAT_FP16 <;>
        simp only [formatModel, formatProgram, FeatureGate.guard, h, hf, testRegs, Prog.run_test,
          Prog.run_raise, Bool.false_eq_true, ↓reduceIte, same] <;> rfl
    · simpa only [formatModel, formatProgram, h] using same .single
    · simpa only [formatModel, formatProgram, h] using same .double

theorem format_reads (ftype : BitVec 2) (program : Format → Prog) {ls : List Loc}
    (feature : Loc.field .FeatureImpl ∈ ls) (each : ∀ f, (program f).Reads ls) :
    (formatProgram ftype program).Reads ls := by
  cases h : Format.select ftype
  · simp only [formatProgram, h]
    exact .raise (fun _ _ _ => rfl)
  · rename_i f
    cases f
    · simp only [formatProgram, h]
      exact testRegs_reads (fun r r' same => FeatureGate.feature_agree .FEAT_FP16 same feature)
        (each .half) (.raise (fun _ _ _ => rfl))
    · simpa only [formatProgram, h] using each .single
    · simpa only [formatProgram, h] using each .double

theorem format_cases (f : BitVec 2) : f = 0#2 ∨ f = 1#2 ∨ f = 2#2 ∨ f = 3#2 := by
  have upper : f.toNat < 4 := f.isLt
  have vals : f.toNat = 0 ∨ f.toNat = 1 ∨ f.toNat = 2 ∨ f.toNat = 3 := by omega
  rcases vals with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))


theorem fpcr_read_run (s : State) : FPCR_read () s = .ok (fpcrAt s.regs) s := by
  rfl

theorem askMerging_run (fpcr : Regs → BitVec 64) (k : Bool → Prog) (s : State) :
    (askMerging fpcr k).run s = (k (mergePlan (fpcr s.regs) s.regs).1).run
      (BtiStep.bumpsState (mergePlan (fpcr s.regs) s.regs).2 s) := by
  unfold askMerging
  cases h : streaming s.regs
  · simp only [testRegs, Prog.run_test, mergePlan, h, Bool.false_eq_true, ↓reduceIte,
      BtiStep.bumpsState, List.foldl_nil]
    cases mergeIfFull (fpcr s.regs) true s.regs <;> rfl
  · simp only [testRegs, mergePlan, Prog.run_test, h, ↓reduceIte, askFullA64_run, BtiStep.bumpsState_regs]
    cases mergeIfFull (fpcr s.regs) (fullA64Plan s.regs).1 s.regs <;> rfl

theorem merging_run (fpcr : BitVec 64) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    IsMerging fpcr s = .ok (mergePlan fpcr s.regs).1
      (BtiStep.bumpsState (mergePlan fpcr s.regs).2 s) := by
  have fp (t : State) := feature_run .FEAT_AFP t
  have sme (t : State) := feature_run .FEAT_SME t
  let t := BtiStep.bumpsState (fullA64Plan s.regs).2 s
  have hr : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have a32 : UsingAArch32 () s = .ok false s :=
    usingAArch32_run s cfg.aarch64 cfg.aa64el0
  have a32' : UsingAArch32 () t = .ok false t :=
    usingAArch32_run t (by simpa only [hr] using cfg.aarch64) (by simpa only [hr] using cfg.aa64el0)
  have full : IsFullA64Enabled () s = .ok (fullA64Plan s.regs).1 t :=
    fullA64Model_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  cases hs : featureAt s.regs .FEAT_SME <;> cases hm : s.regs.PSTATE.SM == 1#1 <;>
    cases ha : featureAt s.regs .FEAT_AFP <;> cases hf : (fullA64Plan s.regs).1 <;>
    simp [IsMerging, HaveSME, HaveAltFP, streaming, mergePlan, mergeIfFull, hs, hm, ha, hf,
      full, fp, sme, hr, a32, a32', bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
      BtiStep.bumpsState] <;> rfl

end IsaWitness.Std.Forms.ScalarFP
