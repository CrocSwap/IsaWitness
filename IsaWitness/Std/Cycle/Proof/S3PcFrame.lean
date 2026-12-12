/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Model.LocFrame.Copy
public import IsaWitness.Std.UserView.UserView.ReleaseSetupFrame

/-!
# PC frames for the entry ELR (pipeline D367 entry subpiece, burn-5)

* `pc_reachExec`: along `ReachExec`, the pre-decode state keeps the cycle-start PC.
* `execInvW_pc` / `execInvW_pc_of_pcFree`: a call state keeps the pre-decode PC when the footprint misses `_PC`.
* `callPc_eq_start`: then a call state's PC is the cycle-start PC. The gap bound itself contains `_PC`
  (`gapFpBound_not_pcFree`), so the condition `PcFree W` is per form (decidable on concrete footprints).
With `undefined_entryV2Elr` / `callSupervisor_call_takenElr` (ELR = PC / PC + 4 of the executing state), this gives the
ELR relative to the cycle-start PC.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem setupStable_pc : SetupStable (fun r : Regs => r._PC) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- The pre-decode state of a `ReachExec` path keeps the cycle-start PC. -/
theorem pc_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) : sX.regs._PC = s.regs._PC := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨-, -, hP4, -⟩ := s4_chain inv s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have h := userMid_stable setupStable_pc sF .__A64 w hStepF hMid
  rw [h, hRegsF]
  exact (setupStable_pc.fetch _ _).trans hP4

/-- Restoring a footprint whose locations are disjoint from `_PC` keeps the PC of the target. -/
theorem restore_pc (fp : Footprint) (a b : Regs) (h : ∀ l ∈ fp, l.overlaps (.field ._PC) = false) :
    (fp.restore a b)._PC = b._PC := by
  induction fp generalizing b with
  | nil => rfl
  | cons l fp ih =>
      change (Footprint.restore fp a (l.copy a b))._PC = b._PC
      rw [ih _ (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
      have hA := Loc.copy_frame l (.field ._PC) (h l (by simp)) a b (.field ._PC) (by simp)
      rw [← hA]
      rfl

theorem execInvW_pc {W : Footprint} {sX u : State} (hI : ExecInvW W sX u)
    (h : ∀ l ∈ W, l.overlaps (.field ._PC) = false) : u.regs._PC = sX.regs._PC := by
  have := congrArg Regs._PC hI.2
  rw [restore_pc _ _ _ h] at this
  exact this

/-- A footprint with no location overlapping `_PC` (decidable: concrete per-form footprints check by `decide`). -/
@[expose] def PcFree (W : Footprint) : Bool := W.all (fun l => !l.overlaps (.field ._PC))

theorem execInvW_pc_of_pcFree {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) (h : PcFree W = true) :
    u.regs._PC = sX.regs._PC :=
  execInvW_pc hI (fun l hl => by
    have := List.all_eq_true.1 h l hl
    simpa using this)

/-- **A call state's PC is the cycle-start PC**, for a PC-free footprint. NOTE: a gap footprint may contain `_PC`
(`takenLocs` has the branch bookkeeping, OutcomeFootprint:70), so the condition is per form. -/
theorem callPc_eq_start {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) {W : Footprint} {u : State} (hI : ExecInvW W sX u) (h : PcFree W = true) :
    u.regs._PC = s.regs._PC :=
  (execInvW_pc_of_pcFree hI h).trans (pc_reachExec H hReach)

/-- Control: the gap footprint bound is NOT PC-free (branch bookkeeping), so the per-form condition is needed. -/
theorem gapFpBound_not_pcFree : PcFree gapFpBound = false := by decide +kernel

end

end IsaWitness.Std.Cycle.Proof
