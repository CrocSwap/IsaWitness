/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr

/-!
# Satisfiability of the `S3SysClosure` rule hypotheses

On Pilot C1's state `witStateLdr` (a strong state, `ExecInvW W witStateLdr witStateLdr`, is part of every witness,
so no rule is satisfied vacuously). The `writeReg` rules use `FPSR` (in `s3DataLocs`, not an entry read).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem witInvW (W : Footprint) : ExecInvW W witStateLdr witStateLdr :=
  execInvW_start W witStateLdr ((UserView.cycleExecReady_iff _).2 ⟨witStateLdr_stepReady, witRegsLdr_nonSecure⟩)
    ⟨witRegsLdr_syncCfg, UserView.thisInstrA64_iff.2 rfl⟩ witRegsLdr_kernelCfg rfl

private theorem fpsr_frames (x : BitVec 64) : Footprint.Frames [.field .FPSR] (Register.FPSR.set x) := by
  intro r
  rfl

private theorem fpsr_data : ∀ l ∈ ([.field .FPSR] : Footprint), l ∈ s3DataLocs := by
  rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel

private theorem fpsr_notEntry :
    ∀ e ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ ([.field .FPSR] : Footprint), UserView.LocAlg.overlap e l = false := by
  rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel

private theorem undef_kind : RaiseKind.of (.Error_Undefined ()) ∈ [RaiseKind.undefined, .see, .unpredictable] := by
  simp [RaiseKind.of]

public section

/-- Mode order, sequencing and branches: hypotheses met by `pure` / `throw` / a register write on Pilot C1. -/
theorem s3SysClosure_bind_sat :
    ∃ (W : Footprint) (sX : State) (a : SailM Unit) (k : Unit → SailM Unit),
      Ps W sX a ∧ (∀ v, Ps W sX (k v)) ∧ (∀ v, Pt W sX (k v)) ∧ Pt W sX a ∧ Pw W sX a ∧ (∀ v, Pw W sX (k v)) ∧
      ExecInvW W sX sX :=
  ⟨[], witStateLdr, pure (), fun _ => throw (.User (.Error_Undefined ())), ps_pure _,
    fun _ => ps_throw _ undef_kind, fun _ => pt_throw _ undef_kind, pt_pure _, pw_pure _,
    fun _ => pw_throw _ undef_kind, witInvW []⟩

/-- The `writeReg` site rules: `FPSR`, in `W` and `s3DataLocs`, not an entry read. -/
theorem s3SysClosure_writeReg_sat :
    ∃ (W : Footprint) (sX : State) (fp : Footprint) (x : BitVec 64),
      W.Pairwise Exception.Disj ∧ fp.Frames (Register.FPSR.set x) ∧ (∀ l ∈ fp, l ∈ W) ∧
      (∀ l ∈ fp, l ∈ s3DataLocs) ∧
      (∀ e ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap e l = false) ∧
      ExecInvW W sX sX :=
  ⟨[.field .FPSR], witStateLdr, [.field .FPSR], 0#64, by simp, fpsr_frames _, fun _ h => h, fpsr_data,
    fpsr_notEntry, witInvW _⟩

/-- The untaken `throw` rule: UNDEFINED. -/
theorem s3SysClosure_throw_sat :
    ∃ (W : Footprint) (sX : State) (e : exception),
      RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable] ∧ ExecInvW W sX sX :=
  ⟨[], witStateLdr, .Error_Undefined (), undef_kind, witInvW []⟩

/-- The `AArch64_SystemAccessTrap` callee rule: target EL1, class 0x18. -/
theorem s3SysClosure_systemAccessTrap_sat :
    ∃ (W : Footprint) (sX : State) (target : BitVec 2) (ec : Int),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧
      (∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) ∧
      ExecInvW W sX sX :=
  ⟨[], witStateLdr, 1#2, 24, witFp, rfl, .inr (.inr rfl), fun _ _ => .inl rfl, witInvW []⟩

/-- The state-frame, assertion and try/catch rules: `occLabel`, a true assertion, a body that raises UNDEFINED
caught by a handler that re-raises it. -/
theorem s3SysClosure_head_sat :
    ∃ (W : Footprint) (sX : State) (m : SailM ChoiceLabel) (b : Bool) (p : SailM Unit)
      (h : exception → SailM Unit),
      (∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) ∧ b = true ∧
      Ps W sX p ∧ Pt W sX p ∧ Pw W sX p ∧
      (∀ u t, RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
        (.error (.User u) t : EStateM.Result (Sail.Error exception) State Unit) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (h u t)) ∧
      (∀ u t, RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
        (.error (.User u) t : EStateM.Result (Sail.Error exception) State Unit) →
        RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (h u t)) ∧
      (∀ u t, RunOK (ExecW sX) (ExcTakenDone W sX)
        (.error (.User u) t : EStateM.Result (Sail.Error exception) State Unit) →
        RunOK (ExecW sX) (ExcTakenDone W sX) (h u t)) ∧
      ExecInvW W sX sX :=
  ⟨[], witStateLdr, PreSail.occLabel 0, true, throw (.User (.Error_Undefined ())), fun u => throw (.User u),
    fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩, rfl, ps_throw _ undef_kind, pt_throw _ undef_kind, pw_throw _ undef_kind,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, witInvW []⟩

/-- The copy-equation bridge: `FPSR` with `L = [FPSR]`. -/
theorem s3SysClosure_frames_sat :
    ∃ (L : Footprint) (x : BitVec 64), L.Pairwise Exception.Disj ∧
      ∀ rs, Register.FPSR.set x rs = L.foldr (fun l acc => l.copy (Register.FPSR.set x rs) acc) rs :=
  ⟨[.field .FPSR], 0#64, by simp, fun _ => rfl⟩

end

/-- The witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, a, k, ha, hk, hkt, hat, haw, hkw, _⟩ := s3SysClosure_bind_sat
  have _ := ps_bind ha hk
  have _ := pt_bind_ps_pt ha hkt
  have _ := pt_bind_pt_pw hat hkw
  have _ := pw_bind haw hkw
  have _ := pt_bind_ps ha hk
  have _ := pt_of_ps ha
  have _ := ps_ite True ha (hk ())
  have _ := pt_ite True hat (hkt ())
  have _ := pw_ite True haw (hkw ())
  obtain ⟨W, sX, fp, x, hWd, hfr, hfpW, hfp, hd, _⟩ := s3SysClosure_writeReg_sat
  have _ := ps_writeReg (sX := sX) hWd Register.FPSR x fp hfr hfpW hfp hd
  have _ := pt_writeReg (W := W) (sX := sX) Register.FPSR x fp hfr hfp
  have _ := pw_writeReg (W := W) (sX := sX) Register.FPSR x fp hfr hfp
  obtain ⟨W, sX, e, hk, _⟩ := s3SysClosure_throw_sat
  have _ := ps_throw (W := W) (sX := sX) (α := Unit) e hk
  have _ := pt_throw (W := W) (sX := sX) (α := Unit) e hk
  have _ := pw_throw (W := W) (sX := sX) (α := Unit) e hk
  obtain ⟨W, sX, target, ec, hW, ha, hEc, hT, _⟩ := s3SysClosure_systemAccessTrap_sat
  have _ := ps_systemAccessTrap hW ha target ec hEc hT
  obtain ⟨W, sX, m, b, p, h, hm, hb, hps, hpt, hpw, hhs, hht, hhw, _⟩ := s3SysClosure_head_sat
  have _ := ps_of_same (W := W) (sX := sX) hm
  have _ := pt_of_same (W := W) (sX := sX) hm
  have _ := pw_of_same (W := W) (sX := sX) hm
  have _ := ps_assert (W := W) (sX := sX) b "" hb
  have _ := pt_assert (W := W) (sX := sX) b "" hb
  have _ := pw_assert (W := W) (sX := sX) b "" hb
  have _ := ps_tryCatch hps hhs
  have _ := pt_tryCatch hpt hht
  have _ := pw_tryCatch hpw hhw
  obtain ⟨L, x, hd, heq⟩ := s3SysClosure_frames_sat
  have _ := frames_of_copy Register.FPSR x L hd heq
  have _ := frames_of_copy_gen (Register.FPSR.set x) L hd heq
  trivial


end IsaWitness.Std.Cycle.Proof
