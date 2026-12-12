/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusPairX
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STLXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STLXR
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
open IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR

private theorem body (b : Bool) (x : Fields) : (prog b x).CallArgs ExcArgsOK G := by
  have hz : dsz x = 32 ∨ dsz x = 64 := by unfold dsz; split <;> simp
  unfold prog ExclStoreCU.exclStoreCUProg
  exact ca_cu _ _ _ fun _ => ca_cu _ _ _ fun _ => ca_eod _ (xstore hz _ _ _ _ _)

public theorem qx_LoadStore_Exclusive_STLXR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
    := by
  intro c hc real _ x
  apply callArgs_partTakenQ
  cases_head hc
  repeat' (rcases hc with _ | ⟨_, hc⟩)
  · exact .setRegs (body false x)
  · exact .setRegs (body true x)
end IsaWitness.Std.Cycle.Proof.S3CensusPair
