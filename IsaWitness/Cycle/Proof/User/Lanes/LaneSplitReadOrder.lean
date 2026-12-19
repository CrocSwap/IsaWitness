/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureReadOrder
public import IsaWitness.Cycle.Proof.User.Lanes.LaneSplitCore

@[expose] public noncomputable section

/-! # L5A (`M3`): `LaneSplitReadOrder` — LD2 `0xff8` and LD3 `0xff0` read-order inversion -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Concrete LD2 split-page read order at `0xff8#64` (`v0`, `v1`): a changed `v0` forces the
first 8-byte read at `0xff8` to succeed, `writeV 0` to succeed, and the read at `0x1000` to
fault. -/
theorem structureReadOrder_ld2_split {acc : AccessDescriptor} {tail : Prog} {s t : State}
    {err : Sail.Error exception}
    (hFirst : (∃ b u, Mem_read 0xff8#64 8 acc s = .ok b u ∧ u.regs = s.regs) ∨
      (∃ u, Mem_read 0xff8#64 8 acc s = .error (.User (.Error_ExceptionTaken ())) u ∧
        projRegs u = projRegs s))
    (hwRet0 : ∀ (b : BitVec 64) (u : State),
      ∃ v, (SimdReg.writeV 0 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 0 128 s.regs) b)).run u = .ok () v)
    (hwRet1 : ∀ (v : State) (b : BitVec 64) (u : State),
      ∃ w, (SimdReg.writeV 1 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 1 128 v.regs) b)).run u = .ok () w)
    (hTail : ∀ w, ∃ z, tail.run w = .ok () z)
    (hChanged : (projRegs t).vlow 0 ≠ (projRegs s).vlow 0)
    (hErr : (loadStructureLane dbl 0 0 0xff8#64 acc
      (loadStructureLane dbl 0 1 0x1000#64 acc tail)).run s = .error err t) :
    ∃ (b : BitVec 64) (u v : State),
      Mem_read 0xff8#64 8 acc s = .ok b u ∧ u.regs = s.regs ∧
      (SimdReg.writeV 0 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 0 128 s.regs) b)).run u = .ok () v ∧
      Mem_read 0x1000#64 8 acc v = .error err t := by
  have hstep : (0xff8#64 : BitVec 64) + 8#64 = 0x1000#64 := ld2Split_addr_step
  rw [← hstep] at hErr ⊢
  exact structureReadOrder_two hFirst hwRet0 hwRet1 hTail hChanged hErr

/-- Three-lane LD3 read-order inversion (`addr`, `addr + 8`, `addr + 16`): if the first read
succeeds and `vlow rt2` changed while the final tail returns, then the first two reads and
writes succeed and the third read at `addr + 16` faults. -/
theorem structureReadOrder_three {rt0 rt1 rt2 : Fin 32} {addr : BitVec 64}
    {acc : AccessDescriptor} {tail : Prog} {s t : State} {err : Sail.Error exception}
    (b0 : BitVec 64) (u0 v0 : State)
    (hRead0 : Mem_read addr 8 acc s = .ok b0 u0)
    (hWrite0 : (SimdReg.writeV rt0 (fun _ =>
      structureElemPut dbl 0 (SimdReg.readV rt0 128 s.regs) b0)).run u0 = .ok () v0)
    (hSecond : (∃ b u, Mem_read (addr + 8#64) 8 acc v0 = .ok b u ∧ u.regs = v0.regs) ∨
      (∃ u, Mem_read (addr + 8#64) 8 acc v0 = .error (.User (.Error_ExceptionTaken ())) u ∧
        projRegs u = projRegs v0))
    (hwRet1 : ∀ (b : BitVec 64) (u : State),
      ∃ v, (SimdReg.writeV rt1 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV rt1 128 v0.regs) b)).run u = .ok () v)
    (hwRet2 : ∀ (v : State) (b : BitVec 64) (u : State),
      ∃ w, (SimdReg.writeV rt2 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV rt2 128 v.regs) b)).run u = .ok () w)
    (hTail : ∀ w, ∃ z, tail.run w = .ok () z)
    (hChanged1 : (projRegs t).vlow rt1 ≠ (projRegs v0).vlow rt1)
    (hErr : (loadStructureLane dbl 0 rt0 addr acc
      (loadStructureLane dbl 0 rt1 (addr + 8#64) acc
        (loadStructureLane dbl 0 rt2 (addr + 8#64 + 8#64) acc tail))).run s = .error err t) :
    ∃ (b1 : BitVec 64) (u1 v1 : State),
      Mem_read (addr + 8#64) 8 acc v0 = .ok b1 u1 ∧ u1.regs = v0.regs ∧
      (SimdReg.writeV rt1 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV rt1 128 v0.regs) b1)).run u1 = .ok () v1 ∧
      Mem_read (addr + 8#64 + 8#64) 8 acc v1 = .error err t := by
  have hNext : (loadStructureLane dbl 0 rt1 (addr + 8#64) acc
      (loadStructureLane dbl 0 rt2 (addr + 8#64 + 8#64) acc tail)).run v0 = .error err t := by
    rw [loadStructureLane] at hErr
    dsimp only [Prog.run, Call.run, Mem.Call.run, bind, EStateM.bind,
      get, getThe, MonadStateOf.get, EStateM.get] at hErr
    change Mem_read addr dbl.lane.bytes acc s = .ok b0 u0 at hRead0
    rw [hRead0] at hErr
    dsimp only at hErr
    rw [thenProg_run] at hErr
    change (SimdReg.writeV rt0 (fun _ =>
      structureElemPut dbl 0 (SimdReg.readV rt0 dbl.bits s.regs) b0)).run u0 = .ok () v0 at hWrite0
    simp only [bind, EStateM.bind, hWrite0] at hErr
    exact hErr
  exact structureReadOrder_two hSecond hwRet1 hwRet2 hTail hChanged1 hNext

end IsaWitness.Cycle.Proof.User.Lanes
