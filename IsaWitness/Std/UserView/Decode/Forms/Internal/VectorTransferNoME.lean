/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorAccessNoME
public import IsaWitness.Std.Forms.VectorTransfer.Umov
public import IsaWitness.Std.Forms.VectorTransfer.DupGeneral
public import IsaWitness.Std.Forms.VectorTransfer.DupScalar
public import IsaWitness.Std.Forms.VectorTransfer.DupVector
public import IsaWitness.Std.Forms.VectorTransfer.InsGeneral
public import IsaWitness.Std.Forms.VectorTransfer.InsVector
public import IsaWitness.Std.Forms.VectorTransfer.Tbl

import all IsaWitness.Std.Forms.VectorTransfer.Umov
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Forms.VectorTransfer.DupGeneral
import all IsaWitness.Std.Forms.VectorTransfer.DupScalar
import all IsaWitness.Std.Forms.VectorTransfer.DupVector
import all IsaWitness.Std.Forms.VectorTransfer.InsGeneral
import all IsaWitness.Std.Forms.VectorTransfer.InsVector
import all IsaWitness.Std.Forms.VectorTransfer.Tbl

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.UserView
open IsaWitness.Std.Forms.VectorTransfer

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem dupScalar_noME {real : Type} [SailReal real] (x : DupScalar.Fields) (s : State)
    (ready : UserReady DupScalar.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupScalar.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (DupScalar.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    DupScalar.decode_eq DupScalar.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [DupScalar.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem dupGeneral_noME {real : Type} [SailReal real] (x : DupGeneral.Fields) (s : State)
    (ready : UserReady DupGeneral.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupGeneral.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupGeneral.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (DupGeneral.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    DupGeneral.decode_eq DupGeneral.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [DupGeneral.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem insVector_noME {real : Type} [SailReal real] (x : InsVector.Fields) (s : State)
    (ready : UserReady InsVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (InsVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    InsVector.decode_eq InsVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [InsVector.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem insGeneral_noME {real : Type} [SailReal real] (x : InsGeneral.Fields) (s : State)
    (ready : UserReady InsGeneral.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsGeneral.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsGeneral.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (InsGeneral.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    InsGeneral.decode_eq InsGeneral.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [InsGeneral.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem dupVector_noME {real : Type} [SailReal real] (x : DupVector.Fields) (s : State)
    (ready : UserReady DupVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (DupVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    DupVector.decode_eq DupVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [DupVector.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem tbl_noME {real : Type} [SailReal real] (x : Tbl.Fields) (s : State)
    (ready : UserReady Tbl.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Tbl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Tbl.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Tbl.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Tbl.decode_eq Tbl.exec_eq x s ready off access taken
  intro t cfg checked
  exact vectorProgram_noME _ _ _ t cfg checked

private theorem moveProg_noME (lane : Nat) (dst : BitVec 5) (value : Regs → BitVec 64)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : AdvSimdAccessEdge s) :
    NoME (moveProg lane dst value).run s ∧ NoSee ((moveProg lane dst value).run s) := by
  let result := GprResult.prog [] dst value
  have returns (t : State) : ∃ u, result.run t = .ok () u := ⟨_, rfl⟩
  by_cases zero : lane = 0
  · have eq := checkFpen_run result s cfg.el0 cfg.noAArch32Above cfg.aa64el0
    have checked := withAccess_noME (AArch64_CheckFPEnabled ()) result.run s
      (fpCheck_of_simdCheck s cfg access) returns
    have receipt : (moveProg lane dst value).run s =
        EStateM.bind (AArch64_CheckFPEnabled ()) (fun _ => result.run) s := by
      simpa only [moveProg, zero, ↓reduceIte] using eq.symm
    refine ⟨noME_iff.2 ?_, by rw [receipt]; exact checked.2⟩
    intro error finish failed
    exact noME_iff.1 checked.1 _ _ (receipt.symm.trans failed)
  · have eq := checkAdvSimd_run result s cfg.el0 cfg.noAArch32Above cfg.aa64el0
    have checked := withAccess_noME (AArch64_CheckFPAdvSIMDEnabled ()) result.run s
      ((advSimdAccessEdge_iff s).1 access) returns
    have receipt : (moveProg lane dst value).run s =
        EStateM.bind (AArch64_CheckFPAdvSIMDEnabled ()) (fun _ => result.run) s := by
      simpa only [moveProg, zero, ↓reduceIte] using eq.symm
    refine ⟨noME_iff.2 ?_, by rw [receipt]; exact checked.2⟩
    intro error finish failed
    exact noME_iff.1 checked.1 _ _ (receipt.symm.trans failed)

theorem umov_noME {real : Type} [SailReal real] (x : Umov.Fields) (s : State)
    (ready : UserReady Umov.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge {s with regs := Register.SEE.set Umov.form.seeIndex s.regs})
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Umov.form.seeIndex s.regs}) :
    NoME (__DecodeExecute (real := real) .__A64 (Umov.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Umov.decode_eq Umov.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Umov.exec]
  split
  · exact moveProg_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

end IsaWitness.Std.UserView.Decode
end
