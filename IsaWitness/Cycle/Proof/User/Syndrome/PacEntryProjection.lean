/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.UndefinedProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection
public import IsaWitness.Cycle.Proof.User.RegisterProjection
public import IsaWitness.ModelIface.Step.Interface.UserPacEntry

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
  [hS : IsaWitness.ModelIface.Step.UserPacEntry.Facts]

theorem pacTrap_projection {sX s : State} (h : ExecW sX s) (hp : projRegs s = projRegs sX)
    {el : BitVec 2}
    (route : (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨
      (el = EL3 ∧ SimdAccess.hasEL3 s.regs = true)) :
    ∃ out, TrapPACUse el s = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ projRegs out = projRegs sX := by
  have user := h.1.1.user
  have frame := h.2.1
  obtain ⟨rec, entry, t, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    hS.pac_take s h.1 frame.1.1 frame.1.2.1 frame.2 el route
  refine ⟨t, run, ⟨spe, ss⟩, Eq.trans ?_ hp⟩
  have he : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := .inr (route.imp And.left And.left)
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id hr
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1]; exact user.el0) (by rw [same.1]; exact user.aarch64) he ht hr kept
    (hV.low el rec _ _ entry ctx quiet _ t take)
  rw [eq, projRegs_congr same.1, projRegs_pc_el0 user.el0]

theorem pacTrapEL2_proj {sX t : State} (hE : ExecW sX t) (hp : projRegs t = projRegs sX)
    (h2 : SimdAccess.el2At t.regs = true) :
    ∃ out, TrapPACUse EL2 t = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ projRegs out = projRegs sX :=
  pacTrap_projection hE hp (.inl ⟨rfl, h2⟩)

theorem pacTrapEL3_projection {W : Footprint} {sX t : State} (h : Faults.ExecInvP W sX t)
    (h3 : SimdAccess.hasEL3 t.regs = true) :
    ∃ out, TrapPACUse EL3 t = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ projRegs out = projRegs sX :=
  pacTrap_projection h.1.1.1 (Faults.projRegs_of_execInvP h) (.inr ⟨rfl, h3⟩)

end IsaWitness.Cycle.Proof.User.Syndrome
