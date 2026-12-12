/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
public import IsaWitness.Std.Cycle.Proof.ReadErrorCalls
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Proof.ReadErrorBase
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
import all IsaWitness.Std.Kit.LoadStore.Sequence
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 1000000
public section
private abbrev dbl : StructureSize := ⟨true, .double⟩

private theorem laneError {s t : State} {i : Fin 32} {a : BitVec 64}
    {acc : AccessDescriptor} {k : Prog} {e : Sail.Error exception}
    (err : (loadStructureLane dbl 0 i a acc k).run s = .error e t) :
    Mem_read a 8 acc s = .error e t ∨ ∃ (b : BitVec 64) (u v : State),
      Mem_read a 8 acc s = .ok b u ∧
      (writeV i (fun _ => structureElemPut dbl 0 (readV i dbl.bits s.regs) b)).run u = .ok () v ∧
      k.run v = .error e t := by
  cases hr : Mem_read a 8 acc s with
  | error f u =>
    left
    simp only [loadStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
      dbl, StructureLaneSize.bytes, hr] at err
    cases err
    rfl
  | ok b u =>
    obtain ⟨v, hw⟩ := writeV_returns i (fun _ => structureElemPut dbl 0 (readV i dbl.bits s.regs) b) u
    refine Or.inr ⟨b, u, v, rfl, hw, ?_⟩
    simp only [loadStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
      dbl, StructureLaneSize.bytes, Bind.bind, EStateM.bind, hr, Prog.thenProg_run] at err
    rw [hw] at err
    exact err

/-- Invert an actual LD2 transfer at the split page. A changed V0 excludes
the first fault. A returning tail excludes a later exception. -/
theorem structureReadOrder {s t r : State} {acc : AccessDescriptor} {finish : BitVec 64 → Prog}
    (h : ExecW r s) (hp : MemReadPremise s 0xff8#64 8 acc)
    (tail : (finish 16#64).Returns) (changed : (projRegs t).vlow 0 ≠ (projRegs s).vlow 0)
    {e : Sail.Error exception}
    (err : (transferLoopProg 2 true (.lane .double ⟨0, by decide⟩) 0 0xff8#64 acc finish).run s =
      .error e t) :
    ∃ (b : BitVec 64) (u v : State), Mem_read 0xff8#64 8 acc s = .ok b u ∧ u.regs = s.regs ∧
      (writeV 0 (fun _ => structureElemPut ⟨true, .double⟩ 0 (readV 0 128 s.regs) b)).run u = .ok () v ∧
      Mem_read 0x1000#64 8 acc v = .error e t := by
  change (loadStructureLane dbl 0 0 0xff8#64 acc
    (loadStructureLane dbl 0 1 0x1000#64 acc (finish 16#64))).run s = .error e t at err
  have frame := readFrame_of_premise h hp
  rcases laneError err with low | ⟨b,u,v,low,write,next⟩
  · rcases frame with ⟨_,_,ok,_⟩ | ⟨_,bad,_,same⟩
    · cases low.symm.trans ok
    · cases low.symm.trans bad
      exact (changed (by rw [same])).elim
  have regs : u.regs = s.regs := by
    rcases frame with ⟨_,_,ok,same⟩ | ⟨_,bad,_⟩
    · cases low.symm.trans ok
      exact same
    · cases low.symm.trans bad
  refine ⟨b,u,v,low,regs,write,?_⟩
  rcases laneError next with high | ⟨_,_,z,_,_,later⟩
  · exact high
  · obtain ⟨_,ok⟩ := tail z
    cases later.symm.trans ok

end
end IsaWitness.Std.Cycle.Proof
