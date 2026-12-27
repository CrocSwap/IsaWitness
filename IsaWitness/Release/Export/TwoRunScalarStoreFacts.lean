/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunScalarStore
public import IsaWitness.Release.Export.TwoRunLdpReadFacts

/-! Sufficient machine and translation facts for a private unsigned-offset store. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.ScalarStore
open IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady StoreFrame IsaWitness.Release.Export.WriteReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

/-- The auxiliary scope at zero supplies machine controls only. All translation and
permission facts for the written bytes refer to the actual destination. -/
structure Facts (pub : Nat → Prop) (va : BitVec 64) (len : Nat) (s : State) (alignment : Nat := len)
    (allow : Nat → Prop := fun pa => ¬ pub pa) : Prop where
  scope : LdpScope pub 0 s
  backed : DataMemoryBacked s
  dest : WriteFootprint allow s va len
  low : va.toNat + len ≤ 2 ^ 55
  normal : ∀ i < len, NormalLeaf s (va + BitVec.ofNat 64 i)
  size : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16
  align : isAligned va alignment = true

variable {allow : Nat → Prop}
variable {len : Nat} {pub : Nat → Prop} {va : BitVec 64} {s t : State}

end IsaWitness.Release.TwoRun.ScalarStore
end
