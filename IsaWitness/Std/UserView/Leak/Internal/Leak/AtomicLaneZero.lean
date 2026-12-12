/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDoneRW
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
public import IsaWitness.Std.Arch.Memory.Internal.AtomicCalls
import all IsaWitness.Std.Kit.Translate.Internal.Spec
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

private theorem atomic_read_ok (c : Cfg) (m : PhysMem) (va : BitVec 64) (pa : Nat) (u : Option LeafUpdate)
    (h : okResult (translate c m ⟨false, true, true, true⟩ va) = some (pa, u)) :
    ∃ v, okResult (translate c m readAccess va) = some (pa, v) := by
  unfold readAccess translate at *
  have hv : c.vaOutOfRange ⟨false, true, true, true⟩ va =
      c.vaOutOfRange ⟨false, true, false, true⟩ va := by unfold Cfg.vaOutOfRange Cfg.addrTop; rfl
  rw [hv] at h
  split at h
  · simp [okResult] at h
  · rename_i good
    rw [ite_eq_right good]
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at h ⊢
    obtain ⟨rd, w⟩ := W
    cases w with
    | error e => obtain ⟨k, l⟩ := e; simp [okResult] at h
    | ok x =>
      obtain ⟨level, a, d, t⟩ := x
      cases hr : (c.el0Perms t d.toNat).r <;> cases hw : (c.el0Perms t d.toNat).w <;>
        cases hu : c.ha && !d.toNat.testBit 10 <;> simp [okResult, hr, hw, hu] at h ⊢ <;> exact h.1

theorem atomic_lane_zero {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (cfg : cfgAt s va = some c) (atom : Atomic.AtomicAcc acc)
    {alt : Alt} (ha : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) :
    el0ReadPA? s va = some pa := by
  have ac : accessOf acc true = ⟨false, true, true, true⟩ := by
    unfold accessOf; rw [atom.gpr, atom.read, atom.write]; rfl
  rw [ac] at ha
  rcases dataTranslation_cases c (memOf s) ⟨false, true, true, true⟩ va rfl with
    ⟨b, _, _, _, _, one, _⟩ | bad
  · rw [one, List.mem_singleton] at ha
    subst b
    obtain ⟨out, upd⟩ := alt
    change out = _ at ok
    subst out
    obtain ⟨v, read⟩ := atomic_read_ok c (memOf s) va pa upd (by unfold okResult; rw [one])
    unfold readAccess at read
    simp [el0ReadPA?, cfg, read]
  · obtain ⟨_, _, fail⟩ := bad alt ha
    rw [fail] at ok
    cases ok


end
end IsaWitness.Std.Leak

