/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunStpWord
public import IsaWitness.Release.Export.TwoRunLdpReadFacts

/-! Sufficient machine and translation facts for a private signed-offset store. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.StpWord
open IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitStp IsaWitness.Release.Export.KitStpExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
open IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady StoreFrame IsaWitness.Release.Export.WriteReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

structure Facts (pub : Nat → Prop) (va : BitVec 64) (s : State)
    (allow : Nat → Prop := fun pa => ¬ pub pa) : Prop where
  scope : LdpScope pub va s
  backed : DataMemoryBacked s
  dest : WriteFootprint allow s va 16
  low : va.toNat + 16 ≤ 2 ^ 55
  normal : ∀ i < 16, NormalLeaf s (va + BitVec.ofNat 64 i)
  align : isAligned va 8 = true

variable {allow : Nat → Prop}
variable {pub : Nat → Prop} {va : BitVec 64} {s t : State}

end IsaWitness.Release.TwoRun.StpWord
end
