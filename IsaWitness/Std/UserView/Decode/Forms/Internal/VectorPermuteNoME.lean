/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorResultNoME
public import IsaWitness.Std.Forms.VectorPermute.Ext
public import IsaWitness.Std.Forms.VectorPermute.Uzp1
public import IsaWitness.Std.Forms.VectorPermute.Zip1

import all IsaWitness.Std.Forms.VectorPermute.Ext
import all IsaWitness.Std.Forms.VectorPermute.Uzp1
import all IsaWitness.Std.Forms.VectorPermute.Zip1

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem uzp1_noME {real : Type} [SailReal real] (x : Uzp1.Fields) (s : State)
    (ready : UserReady Uzp1.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uzp1.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uzp1.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Uzp1.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Uzp1.decode_eq Uzp1.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Uzp1.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem ext_noME {real : Type} [SailReal real] (x : Ext.Fields) (s : State)
    (ready : UserReady Ext.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ext.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ext.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Ext.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Ext.decode_eq Ext.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Ext.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem zip1_noME {real : Type} [SailReal real] (x : Zip1.Fields) (s : State)
    (ready : UserReady Zip1.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Zip1.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Zip1.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Zip1.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Zip1.decode_eq Zip1.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Zip1.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

end IsaWitness.Std.UserView.Decode
end
