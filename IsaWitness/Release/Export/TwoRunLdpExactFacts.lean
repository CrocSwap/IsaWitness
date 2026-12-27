/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.TwoRunLdpExact
public import IsaWitness.Release.Export.TwoRunLdpReadFacts

/-! Sufficient machine and translation facts for a paired read through SP or a GPR. -/
open IsaWitness.Release.Export.ReadReadyView (readReady_of_view unalignedReadOk_of_normal)
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.LdpExact
open IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitLdpExact IsaWitness.Release.Export.KitTwoRunStep

open IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady IsaWitness.Release.Export.ReadReadyView IsaWitness.Release.Export.ReadReadyViewTc
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

/-- The machine scope may be obtained at a different aligned address.
All data, bounds and memory-type hypotheses refer to the actual read address. -/
structure FactsAtN (n : Nat) (pub : Nat → Prop) (anchor va : BitVec 64) (s : State) : Prop where
  scope : LdpScope pub anchor s
  backed : DataMemoryBacked s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s
  low : va.toNat + 16 ≤ 2 ^ 55
  bytes : ∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < n, NormalLeaf s (va + BitVec.ofNat 64 i)

/-- Aligned callers use the read address itself for the machine scope. -/
abbrev FactsAt := FactsAtN 16

variable {n : Nat} {anchor : BitVec 64} {pub : Nat → Prop} {va : BitVec 64} {s : State}

theorem scopeTag {D : AccessDescriptor} {r : Regs} {c : Cfg} (tc : Bool)
    (i : InScope s va (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false true D r) c) :
    InScope s va (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D r) c :=
  ⟨i.cfg,i.el0,i.nonsecure,i.kind,i.plain,i.s1on,i.execEL0,i.aarch64,i.aa64el0,i.noA32,
    i.curSS,i.noSPE,i.debugQuiet,i.descMem⟩

theorem FactsAtN.alignedWide (tc : Bool) (h : FactsAtN n pub va va s) : PairAlignedInScopeAtP va 16 tc s := by
  refine ⟨h.scope.2.2.1,?_⟩
  intro D r ok
  have b := h.scope.2.2.2 D r ok
  constructor
  · intro qty
    obtain ⟨c,i,k⟩ := b.1 qty
    exact ⟨c,scopeTag tc i,k⟩
  · intro qty
    obtain ⟨c,d,i,k,j⟩ := b.2 qty
    refine ⟨c,d,scopeTag tc i,k,?_⟩
    intro alt ha
    obtain ⟨i',k'⟩ := j alt ha
    exact ⟨scopeTag tc i',k'⟩

theorem FactsAtN.aligned (tc : Bool) (h : FactsAtN n pub va va s) (size : n = 8 ∨ n = 16) :
    PairAlignedInScopeAtP va n tc s := by
  rcases size with rfl|rfl
  · have al := h.scope.2.2.1
    have q : inQuantity16 va 8 := by
      apply IsaWitness.Std.Mem.Store.inQuantity16_of
      · simp [isAligned] at al
        omega
      decide
    refine ⟨by simp [isAligned] at al ⊢; omega,?_⟩
    intro D r ok
    refine ⟨fun _ => ?_,fun h => False.elim (h q)⟩
    have b := h.scope.2.2.2 D r ok
    by_cases qty : inQuantity16 va 16
    · obtain ⟨c,i,k⟩ := b.1 qty
      refine ⟨c,scopeTag tc i,?_⟩
      intro alt ha pa a g p e
      obtain ⟨ram,bound,back⟩ := k alt ha pa a g p e
      exact ⟨fun i hi => ram i (by omega),by omega,fun i hi => back i (by omega)⟩
    obtain ⟨c,_,i,k,_⟩ := b.2 qty
    exact ⟨c,scopeTag tc i,k⟩
  exact h.alignedWide tc

theorem FactsAtN.read (size : n = 8 ∨ n = 16) (h : FactsAtN n pub anchor va s) (tc : Bool) (D : AccessDescriptor) :
    ReadReady s va (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) n true := by
  obtain ⟨_,I⟩ := inScope_of_ldpScope h.scope D
  exact readReady_of_view s va _ n true h.backed h.scope.1.memPrem h.sep
    (dataLoadAcc_accGPR0T tc D s.regs)
    (accScope_accGPR0T tc D s.regs h.scope.2.1.1 h.scope.2.1.2)
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) h.bytes
    (fun _ i hi => unalignedReadOk_of_normal (h.bytes i hi) (h.normal i hi))
    (by omega) (fun _ => size)
    (by intro he; cases tc <;> simp [IsaWitness.Std.Mem.accGPR0, IsaWitness.Std.Mem.accGPR] at he)
    (by have := h.low; omega)

end IsaWitness.Release.TwoRun.LdpExact
end
