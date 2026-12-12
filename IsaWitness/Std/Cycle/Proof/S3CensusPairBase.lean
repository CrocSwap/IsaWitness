/- SPDX-License-Identifier: Apache-2.0 -/
module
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

public theorem base (R : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ a, (k a).CallArgs ExcArgsOK G) : (baseProg R k).CallArgs ExcArgsOK G := by
  unfold baseProg
  split
  · unfold spCheckProg
    refine .bump (.skip (.test (.call (fun _ _ => trivial) ?_) ?_))
    · intro _
      refine .peek fun a => Prog.CallArgs.mono ?_ (h a)
      rintro _ ⟨⟨_, _, _, ok, _⟩, _⟩
      exact (dead_sp ok).elim
    · exact .peek fun a => Prog.CallArgs.mono (fun _ e => e.1.1) (h a)
  · exact .peek fun a => Prog.CallArgs.mono (fun _ e => e.1) (h a)

public theorem wbEnd (n : BitVec 5) (w u : Bool) (a : BitVec 64) :
    (wbTail n w u a).CallArgs ExcArgsOK G := by
  unfold wbTail
  repeat' (first | ca_step | (intro _) | split | ca_delta)

public theorem setEnd (z : Nat) (sign unknown : Bool) (t t2 : BitVec 5)
    (v v2 : BitVec z) (n : BitVec 5) (w u : Bool) (a : BitVec 64) :
    (setPair z sign unknown t t2 v v2 (wbTail n w u a)).CallArgs ExcArgsOK G := by
  unfold setPair
  split
  · exact .choose fun _ => .choose fun _ => .setRegs (.setRegs (wbEnd ..))
  · exact .setRegs (.setRegs (wbEnd ..))
end IsaWitness.Std.Cycle.Proof.S3CensusPair
