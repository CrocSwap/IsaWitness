module
public import IsaWitness.Std.Release.Premises.AsyncDesc
public import IsaWitness.Std.Release.Premises.AsyncReadOutside
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Kit.Translate.Internal.View
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) Mem.Store.readAccess va).reads,
        ∀ i < 8, w.1 ≠ a + i)
include mem away

theorem async_walk_outside (va : BitVec 64) (c : Cfg) (cfg : cfgAt s va = some c)
    (a : Nat) (ha : a ∈ (translate c (memOf s) Mem.Store.readAccess va).reads)
    (i : Nat) (hi : i < 8) : t.mem.get? (a + i) = s.mem.get? (a + i) := by
  rw [mem]
  exact fold_bytes_outside _ _ _ (fun w hw => away w hw va c cfg a ha i hi)

variable (regs : t.regs = s.regs)
include regs

/-- No virtual mapping of the written physical bytes is required. -/
theorem async_desc_writes (dis : DescDisjoint s) :
    DescDisjoint t ∧ ∀ va, el0ReadPA? t va = el0ReadPA? s va ∧ el0WritePA? t va = el0WritePA? s va :=
  ⟨async_desc (async_walk_outside mem away) regs dis, async_pa (async_walk_outside mem away) regs⟩

theorem async_read_fault (x : BitVec 64)
    (off : ∀ w ∈ ws, el0ReadPA? s x ≠ some w.1)
    (fault : el0ReadByte? s x = none) : el0ReadByte? t x = none := by
  refine Eq.trans (async_read_local x (cfgAt_regs_only s t x regs)
    (async_walk_outside mem away x) ?_) fault
  intro pa h
  rw [mem]
  exact fold_bytes_outside _ _ _ (fun w hw e => off w hw (by rw [e]; exact h))

theorem async_unmapped (x : BitVec 64) (unmapped : el0ReadPA? s x = none) :
    el0ReadPA? t x = none ∧ el0ReadByte? t x = el0ReadByte? s x :=
  ⟨(async_pa (async_walk_outside mem away) regs x).1.trans unmapped,
    async_read_local x (cfgAt_regs_only s t x regs) (async_walk_outside mem away x)
      (fun _ p => by rw [unmapped] at p; cases p)⟩

end
end IsaWitness.Std.Release
