/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrSystemTrapPhase
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWriteFallback
public import IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Chip.GB10.MsrKnownKeyLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.Discharge
import all IsaWitness.Chip
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
/-- Conditions used by actual EL0 system-register handlers between successive source actions. -/
structure Active (s : State) : Prop where
  phase : CycleExecReady s
  encoding : ThisInstrA64 s.regs
  hardware : MatchesChipFull gb10 s.regs
  enabled : el2At s.regs = true
  tidcp : _get_HCR_EL2_Type_TIDCP (Register.HCR_EL2.get s.regs) = 0#1

theorem Active.same {s t : State} (h : Active s) (regs : t.regs = s.regs) : Active t :=
  ⟨Decode.cycleExecReady_sameRegs regs h.phase, regs.symm ▸ h.encoding,
    regs.symm ▸ h.hardware, regs.symm ▸ h.enabled, regs.symm ▸ h.tidcp⟩

theorem Active.of_vhe {s : State} (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (vhe : VheWitnessShape s) : Active s := by
  have host := vheHostAt vhe
  simp only [hostAt, Bool.and_eq_true] at host
  exact ⟨phase, encoding, vhe.hardware.full, host.1.2, by rw [vhe.hcr]; decide⟩

def Keeps {α : Type} (a : SailM α) : Prop := PresCycleReady Active CycleEpilogueReady a

theorem ofFrame {α : Type} {a : SailM α} (frame : Preserves (fun s : State => s.regs) a) :
    Keeps a := by
  exact presCycleReady_of_pres (fun s (ctx : Active s) => ctx.same (frame s))
    (fun _ h => exec_to_end h.phase)

theorem bind_keeps {α β : Type} {a : SailM α} {k : α → SailM β}
    (first : Keeps a) (rest : ∀ v, Keeps (k v)) : Keeps (a >>= k) :=
  fun s ctx => cycleOutcomeReady_bind (fun _ h => h) (first s ctx) (fun v t _ next => rest v t next)

theorem pure_keeps {α : Type} (v : α) : Keeps (pure v : SailM α) := fun _ h => h

theorem read_keeps {α : Type} (r : RegisterRef Regs α) : Keeps (readReg r : SailM α) := fun _ h => h

theorem readPstate_bind {α : Type} (k : ProcState → SailM α)
    (rest : ∀ p, p.EL = 0#2 → p.nRW = 0#1 → Keeps (k p)) :
    Keeps (readReg Register.PSTATE >>= k) := by
  intro s ctx
  have user := ((cycleExecReady_iff s).1 ctx.phase).1.user
  exact rest s.regs.PSTATE user.el0 user.aarch64 s ctx

theorem throw_keeps {α : Type} (err : exception) : Keeps (sailThrow err : SailM α) :=
  ofFrame (fun _ => rfl)

theorem assert_keeps (ok : Bool) (msg : String) : Keeps (ArmFull.assert ok msg) := by
  cases ok <;> exact ofFrame (fun _ => rfl)

theorem query_keeps {α : Type} (a : SailM α) (runs : ∀ s, ∃ v u, a s = .ok v u ∧ u.regs = s.regs) :
    Keeps a := by
  intro s ctx
  obtain ⟨v, u, ran, regs⟩ := runs s
  rw [ran]
  exact ctx.same regs

theorem write_keeps {α : Type} (r : RegisterRef Regs α) (v : α)
    (observations : ∀ rs, MsrPhaseAgreement rs (r.set v rs))
    (extra : ∀ s, Active s → ThisInstrA64 (r.set v s.regs) ∧ MatchesChipFull gb10 (r.set v s.regs) ∧
      el2At (r.set v s.regs) = true ∧ _get_HCR_EL2_Type_TIDCP (Register.HCR_EL2.get (r.set v s.regs)) = 0#1) :
    Keeps (writeReg r v : SailM PUnit) := by
  intro s ctx
  obtain ⟨enc, matched, enabled, tidcp⟩ := extra s ctx
  exact ⟨cycleExecReady_of_msrPhaseAgreement (observations s.regs) ctx.phase, enc, matched, enabled, tidcp⟩

macro "msr_concrete_write" : tactic => `(tactic|
  exact write_keeps _ _ (fun _ => by msr_phase_write) (fun _ h =>
    ⟨h.encoding, h.hardware, h.enabled, h.tidcp⟩))

theorem pstate_keeps (p : ProcState) (el : p.EL = 0#2) (a64 : p.nRW = 0#1) :
    Keeps (writeReg Register.PSTATE p : SailM PUnit) := by
  intro s ctx
  have user := ((cycleExecReady_iff s).1 ctx.phase).1.user
  have post := cycleExecReady_pstate s p ctx.phase
  have eq : {p with EL := s.regs.PSTATE.EL, nRW := s.regs.PSTATE.nRW} = p := by rw [user.el0, user.aarch64, ← el, ← a64]
  rw [eq] at post
  exact ⟨post, ctx.encoding, ctx.hardware, ctx.enabled, ctx.tidcp⟩

theorem trap_keeps (target : BitVec 2) (ec : Int) (level : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (kind : (ec = 0 ∨ ec = 7 ∨ ec = 24) ∨ ec = 25 ∨ ec = 29) :
    Keeps (AArch64_SystemAccessTrap target ec) := by
  intro s ctx
  have user := ((cycleExecReady_iff s).1 ctx.phase).1.user
  obtain ⟨t, ran, eph⟩ := gb10_msrSystemTrap_ready target ec s ctx.phase ctx.encoding ctx.hardware level
    (fun _ => (el2Enabled_at_user s user).trans ctx.enabled) kind
  rw [ran]
  exact eph

theorem direct_undefined {α : Type} {a : SailM α}
    (runs : ∀ s, s.regs.PSTATE.EL = 0#2 → a s = .error (.User (.Error_Undefined ())) s) : Keeps a := by
  intro s ctx
  rw [runs s ((cycleExecReady_iff s).1 ctx.phase).1.user.el0]
  exact ctx

theorem fallback (op0 : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4) (t : Int) :
    Keeps (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t) := by
  intro s ctx
  have user := ((cycleExecReady_iff s).1 ctx.phase).1.user
  rw [unallocatedSysRegWrite_noTidcp op0 op1 op2 crn crm t s user
      (featureAt_of_commonFeature (matchesChip_of_full ctx.hardware) (by decide)) ctx.tidcp]
  have after : Active (BtiStep.bumpsState (el2Sites s.regs) (bumpState 2888 s)) :=
    ctx.same ((BtiStep.bumpsState_regs _ _).trans rfl)
  split <;> exact after

end IsaWitness.Chip.GB10.MsrPhase

end
