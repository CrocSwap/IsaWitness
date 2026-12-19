/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.UndefinedProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection
public import IsaWitness.Cycle.Proof.User.RegisterProjection
public import IsaWitness.ModelIface.Step.Interface.UserSys

@[expose] public noncomputable section
open IsaWitness.Std.Regime
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [hS : IsaWitness.ModelIface.Step.UserSys.Facts]

theorem sysAccess_runOK2 {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (h : ExecW sX s) (hp : projRegs s = projRegs sX)
    (route : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true))
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (AArch64_SystemAccessTrap el ec s) := by
  have user := h.1.1.user
  have frame := h.2.1
  obtain ⟨rec, entry, t, lvl, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    hS.sys_take s h.1 frame.1.1 frame.1.2.1 frame.2 el ec route supported
  refine runOK2P_of_taken run fun _ => ⟨⟨spe, ss⟩, Eq.trans ?_ hp⟩
  have he : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := lvl.imp_right Or.inl
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id hr
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1]; exact user.el0) (by rw [same.1]; exact user.aarch64) he ht hr kept
    (hV.low el rec _ _ entry ctx quiet _ t take)
  rw [eq, projRegs_congr same.1, projRegs_pc_el0 user.el0]

theorem sysAccess_call_runOK2 {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (h : ExecW sX s) (hp : projRegs s = projRegs sX)
    (route : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true))
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.exc (.systemAccessTrap el ec) : Call Unit).run s) :=
  sysAccess_runOK2 h hp route supported

end IsaWitness.Cycle.Proof.User.Syndrome
