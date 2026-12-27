/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunScalarLoad
public import IsaWitness.Release.Export.TwoRunLdpReadFacts

/-! Sufficient machine and translation facts for a 64-bit unsigned-offset load. -/
open IsaWitness.Release.Export.ReadReadyView (readAt_of_view)
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.ScalarLoad
open IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

structure Facts (pub : Nat → Prop) (va : BitVec 64) (s : State) : Prop where
  scope : LdpScope pub va s
  read : (el0ReadByte? s va).isSome

variable {pub : Nat → Prop} {va : BitVec 64} {s t : State}

theorem Facts.backed (h : Facts pub va s) (D : AccessDescriptor) :
    Backed s va 8 (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs) := by
  let acc := IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs
  obtain ⟨c,pa,u,cfg,_,hit,_⟩ := readAt_of_view (al := true) h.read (by simp)
  have ok : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa,u) := hit
  obtain ⟨_,_,_,single⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa u ok
  have b := h.scope.2.2.2 D s.regs h.scope.2.1
  change Backed s va 8 acc
  by_cases qty : inQuantity16 va 16
  · obtain ⟨d,I,k⟩ := b.1 qty
    have eq := Option.some.inj (I.cfg.symm.trans cfg)
    subst d
    refine ⟨c,I,?_⟩
    intro alt ha
    specialize k alt ha
    rw [single,List.mem_singleton] at ha
    subst alt
    obtain ⟨ram,bound,back⟩ := k pa _ _ _ rfl
    exact ⟨_,_,_,_,rfl,fun i hi => ram i (by omega),by omega,fun i hi => back i (by omega)⟩
  · obtain ⟨d,_,I,k,_⟩ := b.2 qty
    have eq := Option.some.inj (I.cfg.symm.trans cfg)
    subst d
    refine ⟨c,I,?_⟩
    intro alt ha
    specialize k alt ha
    rw [single,List.mem_singleton] at ha
    subst alt
    exact ⟨_,_,_,_,rfl,k pa _ _ _ rfl⟩

end IsaWitness.Release.TwoRun.ScalarLoad
end
