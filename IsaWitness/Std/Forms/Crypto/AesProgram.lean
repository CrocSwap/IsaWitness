/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.AesExec
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.SimdVectorStore

@[expose] public section

-- CORE: The shared program composes the verified access checks, AES transform, and framed vector write.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto

def aesProgram (op : AesOperation) (dst src : Fin 32) : Prog :=
  checkAdvSimd (BtiStep.bumps (aesSites op) (SimdReg.writeV dst (aesResult op dst src)))

theorem aesProgram_run (op : AesOperation) (dst src : Fin 32) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    aesModel op dst src s = (aesProgram op dst src).run s := by
  rw [aesModel_run, aesProgram, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  cases hx : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [EStateM.bind, hx]
  | ok v t =>
    cases v
    have hr := checkAdvSimd_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 hx
    let out := BtiStep.bumpsState (aesSites op) t
    have ho : out.regs = t.regs := BtiStep.bumpsState_regs _ _
    have cfg : ReadyBtiStep.ExecutionConfig out.regs := by rwa [ho, hr]
    simp only [EStateM.bind, hx, BtiStep.run_bumps]
    have h := SimdReg.writeV_run dst (by simp [SimdReg.Width]) (aesResult op dst src) out cfg
    rwa [ho] at h

def aesReads : List Loc :=
  BtiStep.btiReads ++ accessReads ++ SimdReg.lengthReads ++ VectorEnable.stateReads ++
    (List.finRange 32).map Loc.z

theorem aesReads_z (i : Fin 32) : Loc.z i ∈ aesReads := by
  simp [aesReads]

theorem aesResult_reads (op : AesOperation) (d n : Fin 32) : ReadsRegs aesReads (aesResult op d n) := by
  intro r r' h
  have hd := SimdReg.agree_Z h d (aesReads_z d)
  have hn := SimdReg.agree_Z h n (aesReads_z n)
  cases op <;> simp [aesResult, SimdReg.readV, hd, hn]

def aesExecSpec {F : Type} (op : AesOperation) (d n : F → Fin 32) : BtiStep.ExecSpec F where
  prog x := aesProgram op (d x) (n x)
  reads := aesReads
  bti_reads l hl := by simp [aesReads, hl]
  prog_reads x := by
    unfold aesProgram
    apply checkAdvSimd_reads (by intro l hl; simp [aesReads, hl])
    apply BtiStep.bumps_reads
    apply SimdReg.writeV_reads
    · intro l hl; simp [aesReads, hl]
    · intro l hl; simp [aesReads, hl]
    · intro l hl; simp [aesReads, hl]
    · exact aesReads_z _
    · exact aesResult_reads _ _ _

theorem aesFeatureExecEq {F : Type} (op : AesOperation) (d n : F → Fin 32) :
    ReadyBtiStep.ExecEq (FeatureProgram.body .FEAT_AES (fun x => aesModel op (d x) (n x)))
      (FeatureProgram.wrap .FEAT_AES (aesExecSpec op d n)) := by
  intro x s ready
  cases hf : featureAt s.regs .FEAT_AES <;>
    simp only [FeatureProgram.body, FeatureGate.guard, FeatureProgram.wrap, Prog.run_test, hf,
      Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact aesProgram_run op _ _ s ready

end IsaWitness.Std.Forms.Crypto
