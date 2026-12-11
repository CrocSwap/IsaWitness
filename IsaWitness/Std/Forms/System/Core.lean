/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Forms.System.Core.Defs
import all IsaWitness.Std.Forms.System.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Forms.System

set_option autoImplicit false

theorem callBody_run {F : Type} (call : F → Call Unit) (x : F) (s : State) :
    ((callBody call).prog x).run s = (call x).run s := by
  simp only [callBody, Prog.run_call, Prog.run_done]
  generalize (call x).run s = result
  cases result with
  | ok value _ => cases value; rfl
  | error _ _ => rfl

theorem beforeCall_run {F : Type} (call : F → Call Unit) (body : BtiStep.ExecSpec F) (x : F) (s : State) :
    ((beforeCall call body).prog x).run s = (do (call x).run; (body.prog x).run : SailM Unit) s := by
  simp only [beforeCall, Prog.run_call, bind, EStateM.bind]
  cases h : (call x).run s <;> rfl

theorem markCompatible_reads {reads : List Loc} {body : Prog} (bti : Bool)
    (h : body.Reads reads) : (markCompatible bti body).Reads reads := by
  cases bti
  · exact h
  · refine .setRegs ?_ h
    intro _ _ r r' _ _ l hl
    simp only [List.mem_singleton] at hl
    subst l
    rfl

/-- CORE: the compatibility write makes the model's BTI check return
normally, with every other field unchanged. -/
theorem markCompatible_run (bti : Bool) (s : State) (exec : SailM Unit) (body : Prog)
    (hb : featureAt s.regs .FEAT_BTI = bti)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hexec : ∀ t, exec t = body.run t) :
    (do
      let active ← HaveBTIExt ()
      if active then SetBTypeCompatible true else pure ()
      __ArmCertEndOfDecode ()
      exec : SailM Unit) s = (markCompatible bti body).run s := by
  have active : HaveBTIExt () s = .ok bti s := by
    simpa only [HaveBTIExt, feature_run, hb]
  cases bti
  · simp only [bind, EStateM.bind, active, Bool.false_eq_true, ite_false,
      eod_off s hb, hexec, markCompatible]
  · let next : State := { s with regs := Register.BTypeCompatible.set true s.regs }
    have rejected : btiFault next = false := by simp [next, btiFault]
    have checked : __ArmCertEndOfDecode () next = .ok () next := by
      rw [eod_on_btc next hb nrw aa64, btc_run next hb nrw aa64, rejected]
      rfl
    simp only [bind, EStateM.bind, active, ite_true, SetBTypeCompatible, PreSail.writeReg_apply]
    simp only [markCompatible, ite_true, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set]
    have checkedAfterWrite :
        __ArmCertEndOfDecode () { s with regs := Register.BTypeCompatible.set true s.regs } =
          .ok () { s with regs := Register.BTypeCompatible.set true s.regs } := checked
    rw [checkedAfterWrite]
    exact hexec _

end IsaWitness.Std.Forms.System
