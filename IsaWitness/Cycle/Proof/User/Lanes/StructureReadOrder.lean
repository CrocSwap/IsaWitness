/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.DoubleLane
public import IsaWitness.Cycle.Proof.User.Lanes.StructureLaneOrder

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureReadOrder` — two-lane LD2 read-order inversion -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Invert a two-lane double-word load sequence (`loadStructureLane` at `addr` then `addr + 8`).
If the first read preserves `projRegs` on error and preserves `regs` on success, the final tail
always returns, and `vlow rt` changed, then the first read succeeded, `writeV rt` succeeded, and
the second read at `addr + 8` faulted. -/
theorem structureReadOrder_two {rt rt2 : Fin 32} {addr : BitVec 64} {acc : AccessDescriptor}
    {tail : Prog} {s t : State} {err : Sail.Error exception}
    (hFirst : (∃ b u, Mem_read addr 8 acc s = .ok b u ∧ u.regs = s.regs) ∨
      (∃ u, Mem_read addr 8 acc s = .error (.User (.Error_ExceptionTaken ())) u ∧
        projRegs u = projRegs s))
    (hwRet : ∀ (b : BitVec 64) (u : State),
      ∃ v, (SimdReg.writeV rt (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV rt 128 s.regs) b)).run u = .ok () v)
    (hwRet2 : ∀ (v : State) (b : BitVec 64) (u : State),
      ∃ w, (SimdReg.writeV rt2 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV rt2 128 v.regs) b)).run u = .ok () w)
    (hTail : ∀ w, ∃ z, tail.run w = .ok () z)
    (hChanged : (projRegs t).vlow rt ≠ (projRegs s).vlow rt)
    (hErr : (loadStructureLane dbl 0 rt addr acc
      (loadStructureLane dbl 0 rt2 (addr + 8#64) acc tail)).run s = .error err t) :
    ∃ (b : BitVec 64) (u v : State),
      Mem_read addr 8 acc s = .ok b u ∧ u.regs = s.regs ∧
      (SimdReg.writeV rt (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV rt 128 s.regs) b)).run u = .ok () v ∧
      Mem_read (addr + 8#64) 8 acc v = .error err t := by
  rcases loadStructureLane_error_cases hErr hwRet with low | ⟨b, u, v, low, write, next⟩
  · rcases hFirst with ⟨_, _, ok, _⟩ | ⟨_, bad, same⟩
    · cases low.symm.trans ok
    · cases low.symm.trans bad
      exact (hChanged (by rw [same])).elim
  · have hregs : u.regs = s.regs := by
      rcases hFirst with ⟨_, _, ok, same⟩ | ⟨_, bad, _⟩
      · cases low.symm.trans ok; exact same
      · cases low.symm.trans bad
    refine ⟨b, u, v, low, hregs, write, ?_⟩
    rcases loadStructureLane_error_cases next (hwRet2 v) with high | ⟨_, _, z, _, _, later⟩
    · exact high
    · obtain ⟨_, ok⟩ := hTail z
      cases later.symm.trans ok

end IsaWitness.Cycle.Proof.User.Lanes
