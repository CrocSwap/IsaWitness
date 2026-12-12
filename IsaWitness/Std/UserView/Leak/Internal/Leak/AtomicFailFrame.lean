/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDoneRW
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
public import IsaWitness.Std.Arch.Memory.Internal.AtomicCalls
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

/-- A failed comparison performs only the translation update. The original
descriptor separation therefore suffices for every subsequently visible byte. -/
theorem atomicFail_frame {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t : State} {cmp op old : BitVec (8*n)} {c : Cfg}
    (cfg : cfgAt s va = some c) (gpr : acc.acctype = .AccessType_GPR)
    (sep : DescDisjoint s) (post : Atomic.AtomicPost c va acc cmp op s old t)
    (fail : (Atomic.result acc.modop old cmp op).1 = true) :
    ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s q = some b := by
  obtain ⟨alt, ha, pa, attrs, ng, gp, ok, vals, mem, regs, _⟩ := post
  simp only [fail, ↓reduceIte] at mem
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  intro q b seen
  obtain ⟨_, _, value, before⟩ := fault_update_frame (takenInv_refl s) sep cfg data ha mem
    (cfgAt_regs_only s t q regs) seen
  exact before.trans value

theorem atomicFail_doneCut_of_events {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t : State} {cmp op old : BitVec (8*n)} {c : Cfg}
    (cfg : cfgAt s va = some c) (gpr : acc.acctype = .AccessType_GPR)
    (sep : DescDisjoint s) (post : Atomic.AtomicPost c va acc cmp op s old t)
    (fail : (Atomic.result acc.modop old cmp op).1 = true)
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(false, va, n)]) :
    MemDoneCut s t [(false, va, n)] [] := by
  refine ⟨ev.1, Nat.le_refl _, ?_, ?_, fun q _ b => atomicFail_frame cfg gpr sep post fail q b⟩
  · intro b; rw [List.take_length]; exact ev.2 b
  · rw [List.take_length, writeVAs_accBytes_read]; rfl

end
end IsaWitness.Std.Leak

