/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Flat.FlatLE
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.FlatLEProps
public import IsaWitness.ModelIface.Step.Export.UserMemFetch
public import IsaWitness.Release.Export.Memory.Atomic.OrderedCutFold
public import IsaWitness.Release.Export.Memory.Atomic.OrderedCutRunDefs
public import IsaWitness.Release.Export.Proof.Effects.RetryNoDataV3

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

def atomicImage (s : State) (ws : List (BitVec 64 × BitVec 8)) : State :=
  { s with mem := ws.foldl (fun m w => m.insert w.1.toNat w.2) s.mem }

def atomicOperand (s : State) (va : BitVec 64) (k : Nat) : BitVec k :=
  BitVec.ofNat k (FlatLE.leVal (fun x => s.mem.getD x 0) va.toNat (k / 8))

noncomputable def atomicHandler : Handler
  | _, .mem (@Mem.Call.atomic k va cmp op a), s =>
    let old := atomicOperand s va k
    .ok old (atomicImage s (atomicWritesR s.regs (.mem (.atomic va cmp op a)) old))
  | _, c, s => c.run s

end IsaWitness.Std.Leak
