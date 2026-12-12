/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusPairBase
public import IsaWitness.Std.Kit.Memory.Defs.ExclStoreCU
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
namespace IsaWitness.Std.Cycle.Proof.S3CensusPair
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option autoImplicit false
variable {G : Regs → Prop}

private theorem xb (n : BitVec 5) (unk : Bool) {k : BitVec 64 → Prog}
    (h : ∀ a, (k a).CallArgs ExcArgsOK G) : (exclBaseProg n unk k).CallArgs ExcArgsOK G := by
  unfold exclBaseProg
  split
  · exact base _ h
  split
  · exact .choose h
  · exact base _ h

private theorem xd (z : Nat) (t : BitVec 5) (unk : Bool) {k : BitVec z → Prog}
    (h : ∀ a, (k a).CallArgs ExcArgsOK G) :
    ((if unk then Prog.choose 6 (.bits z) else Prog.peek (storeData z t)) k).CallArgs ExcArgsOK G := by
  split
  · exact .choose h
  · exact .peek fun _ => Prog.CallArgs.mono (fun _ e => e.1) (h _)

private theorem xw {s : State} {z : Nat} (hz : z = 32 ∨ z = 64) (v : BitVec 64)
    (tc : Bool) (seed : AccessDescriptor) (x : BitVec (dbytes z * 8)) :
    ExcArgsOK s (.mem (.write v (dbytes z) (accExLDST0 .MemOp_STORE true tc seed s.regs) x)) := by
  rcases hz with rfl | rfl <;> ca_red <;> ca_mem

private theorem tailX (ar : BitVec 1) (ld : Bool) :
    (speExtendedTail ar 1#1 0#1 ld).CallArgs ExcArgsOK G := by
  refine .test (.call ?_ fun _ => .done) .done
  rintro s ⟨_, t, eq, h⟩
  change Register.SPESampleInFlight.get s.regs = true
  rw [← eq]; exact h

public theorem xstore {z : Nat} (hz : z = 32 ∨ z = 64) (u w : Bool) (n rs t : BitVec 5) :
    (exclStoreSingleProg true z u w n rs t).CallArgs ExcArgsOK G := by
  unfold exclStoreSingleProg accExLDSTProg accDescProg
  refine .bump (.bump (.choose fun seed => .skip (.peek fun acc => xb n u fun a => ?_)))
  refine xd _ _ _ fun _ => .call ?_ fun pass => ?_
  · intro s _
    rcases hz with rfl | rfl <;> ca_red <;> ca_mem
  split
  · refine .call ?_ fun _ => .choose fun _ => .setRegs (tailX ..)
    rintro s ⟨p, q, hp, ok, eq⟩
    have hf := S3CallsQ.okAcc_of ok eq (by trivial)
    have e : inR p.regs = inR s.regs := by
      unfold inR
      rw [hf.1, hf.2.1, hf.2.2]
    refine excArgs_write_transfer (a := a) (x := 0) ?_ e
    rw [← hp.2]
    exact xw hz _ _ _ _
  · refine .test (.call ?_ fun _ => .setRegs (tailX ..)) (.setRegs (tailX ..))
    rintro s ⟨_, t', eq, h⟩
    change Register.SPESampleInFlight.get s.regs = true
    rw [← eq]; exact h
end IsaWitness.Std.Cycle.Proof.S3CensusPair
