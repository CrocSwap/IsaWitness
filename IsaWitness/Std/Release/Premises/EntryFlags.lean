/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.QueryFlags
import IsaWitness.Std.Arch.Exception.Internal.A64Tail
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import IsaWitness.Std.Model.EndOfDecode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Std.Exception
set_option autoImplicit false
public section

private theorem query_flags_of_ok (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (psr : BitVec 64) (hp : Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s psr) :
    savedFlags psr = s.regs.PSTATE.N +++ (s.regs.PSTATE.Z +++ (s.regs.PSTATE.C +++ s.regs.PSTATE.V)) := by
  have hMode : UsingAArch32 () s = .ok false s := by
    cases hu : UsingAArch32 () s with
    | error => simp only [Query, GetPSRFromPSTATE, bind, EStateM.bind, hu] at hp; cases hp
    | ok b t =>
      have hb := usingAArch32_val s t b hu
      rw [usingAArch32_state s t b hu, hb, hRW]
      rfl
  simp [Query, GetPSRFromPSTATE, bind, EStateM.bind, pure_apply, PreSail.readReg_apply, hMode, hRW,
    HavePANExt, HaveMTEExt, HaveGCS, HaveDITExt, HaveUAOExt, HaveFeatNMI, HaveSSBSExt, HaveBTIExt,
    sail_ite_apply, factor_ok_ite, ArmFull.assert, PreSail.assert] at hp
  subst psr
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange]
  repeat' first
    | rw [savedFlags_set]
    | (rw [savedFlags_cond]; case h => decide)
    | (rw [savedFlags_update]; case h => decide)

private theorem unpack_flags (x : BitVec 64) (a b c d : BitVec 1)
    (h : savedFlags x = a +++ (b +++ (c +++ d))) :
    x.extractLsb' 31 1 = a ∧ x.extractLsb' 30 1 = b ∧
    x.extractLsb' 29 1 = c ∧ x.extractLsb' 28 1 = d := by
  have e (i : Nat) (hi : i < 4) := congrArg (fun v : BitVec 4 => v.getLsbD i) h
  have h3 := e 3 (by decide)
  have h2 := e 2 (by decide)
  have h1 := e 1 (by decide)
  have h0 := e 0 (by decide)
  simp only [savedFlags, BitVec.getLsbD_extractLsb', BitVec.append_eq, BitVec.getLsbD_append] at h3 h2 h1 h0
  simp (config := {decide := true}) at h3 h2 h1 h0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    obtain rfl : i = 0 := by omega
  all_goals simp_all

theorem entrySpsrNzcv_proved : EntrySpsrNzcv := by
  unfold EntrySpsrNzcv
  intro s psr q rec d hRW hp he
  apply unpack_flags
  unfold entrySpsr Sail.BitVec.updateSubrange
  rw [savedFlags_cond _ _ _ _ _ (by decide), savedFlags_cond _ _ _ _ _ (by decide), he]
  exact query_flags_of_ok s hRW psr hp

end
end IsaWitness.Std.Exception
