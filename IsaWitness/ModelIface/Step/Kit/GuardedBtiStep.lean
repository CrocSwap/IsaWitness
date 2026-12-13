/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.GuardedBtiStep.Defs
import IsaWitness.ModelIface.Step.Kit.GuardedBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
A decode may reject an encoding after its draws and before its end-of-decode
check. A failed encoding then raises UNDEFINED independent of BTI. Successful
encodings use the existing BTI step theorem on the subtype of valid fields.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.GuardedBtiStep

open BtiStep

variable {F : Type}

theorem sat (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none)
    (E : ExecSpec F) (reject : F → Bool) (ks : List Nat) :
    ∀ c ∈ cases E reject f.seeIndex ks, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact BtiStep.sat f hidx hfl E f.seeIndex ks (caseOff E f.seeIndex ks) (List.Mem.head _)
  rcases List.mem_cons.1 hc with rfl | hc
  · exact BtiStep.sat f hidx hfl E f.seeIndex ks (caseOn E f.seeIndex ks)
      (List.Mem.tail _ (List.Mem.head _))
  cases hc

theorem covers (f : Form) (E : ExecSpec F) (reject : F → Bool) (ks : List Nat)
    (s : State) : ∃ c ∈ cases E reject f.seeIndex ks, c.ctx.Holds s.regs := by
  cases h : featureAt s.regs .FEAT_BTI
  · refine ⟨formCase E reject f.seeIndex ks false, List.Mem.head _, ?_⟩
    intro a ha; simp only [formCase, List.mem_singleton] at ha
    subst a; simp [Atom.holds, h]
  · refine ⟨formCase E reject f.seeIndex ks true, List.Mem.tail _ (List.Mem.head _), ?_⟩
    intro a ha; simp only [formCase, List.mem_singleton] at ha
    subst a; simp [Atom.holds, h]

private theorem formCase_reads (E : ExecSpec F) (reject : F → Bool)
    (see : Int) (ks : List Nat) (bti : Bool) (real : Type) [SailReal real] (x : F) :
    ((formCase E reject see ks bti).prog real x).Reads E.reads := by
  apply prefix_reads
  split
  · exact .raise (fun _ _ _ => rfl)
  cases bti
  · exact E.prog_reads x
  · exact .test (fun s s' h => btiFault_agree E.bti_reads s s' h)
      (.call (fun s s' h => by simp only [pcBits_agree E.bti_reads s s' h])
       (fun _ => E.prog_reads x))
      (E.prog_reads x)

theorem reads (E : ExecSpec F) (reject : F → Bool) (see : Int) (ks : List Nat) :
    ∀ c ∈ cases E reject see ks, ∀ (real : Type) [SailReal real] (x : F), (c.prog real x).Reads
        E.reads :=
      by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact formCase_reads E reject see ks false
  rcases List.mem_cons.1 hc with rfl | hc
  · exact formCase_reads E reject see ks true
  cases hc

noncomputable def spec {f : Form} (E : ExecSpec F) (ks : List Nat) (reject : F → Bool)
    (enc : F → BitVec 32) (encode_mask : ∀ x, enc x &&& f.mask = f.value)
    (encode_inj : Function.Injective enc)
    (encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, enc x =
     w)
    (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) : FormSpec f where
  Fields := F
  encode := enc
  encode_mask := encode_mask
  encode_inj := encode_inj
  encode_onto := encode_onto
  cases := cases E reject f.seeIndex ks
  sat := sat f hidx hfl E reject ks
  covers s _ := covers f E reject ks s
  reads := E.reads
  reads_ok := reads E reject f.seeIndex ks

private def onValid (E : ExecSpec F) (reject : F → Bool) :
    ExecSpec { x : F // reject x = false } where
  prog x := E.prog x.val
  reads := E.reads
  prog_reads x := E.prog_reads x.val
  bti_reads := E.bti_reads

private theorem useDecode {enc : F → BitVec 32} {body : F → SailM Unit} {reject : F → Bool}
    {see : Int} {ks : List Nat} (hdec : DecodeEq enc body reject see ks) :
    BtiStep.DecodeEq (fun (x : { x : F // reject x = false }) => enc x.val)
      (fun x => body x.val) see ks := by
  intro real _ x pc s ready
  simpa only [x.property, Bool.false_eq_true, ↓reduceIte] using hdec real x.val pc s ready

private theorem stepCase {f : Form} {E : ExecSpec F} {ks : List Nat} {enc : F → BitVec 32}
    {body : F → SailM Unit} {reject : F → Bool}
    (hdec : DecodeEq enc body reject f.seeIndex ks) (hexec : ExecEq body E) (bti : Bool)
    (real : Type) [SailReal real] (x : F) (pc : Int) (s : State) (ready : UserReady f s)
    (hctx : (formCase E reject f.seeIndex ks bti).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s =
      ((formCase E reject f.seeIndex ks bti).prog real x).run s := by
  cases hs : reject x
  · let valid : { x : F // reject x = false } := ⟨x, hs⟩
    have exec : ExecEq (fun (v : { x : F // reject x = false }) => body v.val) (onValid E reject) :=
      fun v => hexec v.val
    cases bti
    · simpa only [caseOff, formCase, afterDecode, valid, onValid, hs, Bool.false_eq_true,
                  ↓reduceIte] using
        BtiStep.step_off (f := f) (useDecode hdec) exec real valid pc s ready hctx
    · simpa only [caseOn, formCase, afterDecode, valid, onValid, hs, Bool.false_eq_true,
                  ↓reduceIte] using
        BtiStep.step_on (f := f) (useDecode hdec) exec real valid pc s ready hctx
  · rw [hdec real x pc s (ready_see f s ready)]
    simp only [formCase, hs, ↓reduceIte, decodePrefix, Prog.run_setRegs, run_bumps, undef,
               Prog.run_raise]
    rfl

theorem spec_step {f : Form} {E : ExecSpec F} {ks : List Nat} {enc : F → BitVec 32}
    {reject : F → Bool} {em ei eo hidx hfl} {body : F → SailM Unit}
    (hdec : DecodeEq enc body reject f.seeIndex ks) (hexec : ExecEq body E) :
    StepTheorem (spec (f := f) E ks reject enc em ei eo hidx hfl) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact stepCase hdec hexec false
  rcases List.mem_cons.1 hc with rfl | hc
  · exact stepCase hdec hexec true
  cases hc


end IsaWitness.Std.GuardedBtiStep
