/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
public import IsaWitness.Std.UserView.Exception.Internal.Frames.S1WalkFrames
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkAllE
import all IsaWitness.Std.UserView.Translate.Internal.Frames.S1WalkFacts
import all IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultLeaves
import all IsaWitness.Std.UserView.Exception.Internal.Frames.CacheWalkFaultLoop
import IsaWitness.Std.Arch.Translate.Internal.Loop.WalkLoopBodies

/-!
# The nested CAS loop of the EL20 64-bit stage-1 walk (`s1_loop0`), hardware AF updates off

With `haft = 0` the table arm never changes the descriptor, so the retry loop runs one body step.
Proof by surge-stageb (CacheWalkInnerHaftOffAllE).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate.Loop.WalkLoopBodies
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 200000


private abbrev InnerTup :=
  Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × BitVec 64 × Bool ×
    FaultRecord × BitVec 2 × TTWState

private def InnerInv (acc : AccessDescriptor) (x : InnerTup) : Prop :=
  ShapeOK acc x.2.2.2.2.1 ∧ LevelOK x.2.2.2.2.1.level ∧ LevelOK x.2.2.2.2.2.2.2.2.2.level

private theorem frameValues {α : Type} {base : State} {action : SailM α} {post : α → Prop}
    (frame : Preserves walkSnapshot action) (ok : OkAll action post) : AllS base post action := by
  intro s same v t actual
  exact ⟨(success_projection walkSnapshot action frame s t v actual).trans same, ok s v t actual⟩

private theorem InnerFault.addressSize {acc : AccessDescriptor} {f : FaultRecord}
    (good : WalkResult acc f) : WalkResult acc { f with statuscode := .Fault_AddressSize } :=
  ⟨good.1, good.2.1, .inr (.inr (.inl rfl))⟩

private theorem InnerFault.translation {acc : AccessDescriptor} {f : FaultRecord}
    (good : WalkResult acc f) : WalkResult acc { f with statuscode := .Fault_Translation } :=
  ⟨good.1, good.2.1, .inr (.inl rfl)⟩

private theorem WalkResult.innerGoal {acc : AccessDescriptor} {f : FaultRecord}
    (h : WalkResult acc f) : ShapeOK acc f ∧ LevelOK f.level :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2⟩, h.2.1⟩

/-- One 64-bit inner iteration with hardware table access-flag updates disabled. -/
private theorem s1Inner64_haftOff_allE (base : State) (wp : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (table : FullAddress) (ad : AddressDescriptor) (root : TTWState) (mr : Bool)
    (values : InnerTup) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1) (initial : InnerInv acc values) :
    AllE base (fun pair => InnerInv acc pair ∧ True) (WalkGoal acc)
      (s1_loop0_body wp va .Regime_EL20 acc 64 table ad root mr values) := by
  obtain ⟨aligned, oldAddress, descriptor, oldType, fault, newDesc, s1aarch64, s2fault, skl, ws⟩ := values
  obtain ⟨⟨access, stage, gpc, code⟩, initialLevel, currentLevel⟩ := initial
  have good : WalkResult acc fault := ⟨⟨access, stage, gpc⟩, initialLevel, code⟩
  unfold s1_loop0_body
  dsimp only
  simp only [d128, haft, BitVec.reduceBEq, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind]
  refine AllE.bind (AllE.lift (frameValues
    (S1WF.ArmFull.Functions.AArch64_DecodeDescriptorType 64 descriptor 0#1 wp.ds wp.tgx ws.level)
    (decodeTable_level descriptor wp.ds wp.tgx ws.level currentLevel))) ?_
  intro kind onTable
  refine AllE.bind (Q := fun output => output.2.2.1 = descriptor ∧ WalkResult acc output.2.1 ∧
      FaultLevel output.2.2.2.2.level) ?_ ?_
  · cases kind with
    | DescriptorType_Table =>
      refine AllE.bind (AllE.lift (frameValues
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateTable 64 ws mr .Regime_EL20 wp descriptor)
        (nextTable64_level ws mr .Regime_EL20 wp descriptor d128))) ?_
      intro next level
      refine AllE.bind (AllE.lift (AllS.ofPreserves
        (S1WF.ArmFull.Functions.AArch64_TTEntryAddress next.level 0#1 0#2 wp.tgx wp.txsz va next.baseaddress))) ?_
      intro address _
      refine AllE.bind (AllE.lift (AllS.ofPreserves
        (S1WF.ArmFull.Functions.AArch64_OAOutOfRange address.address 0#1 wp.ps wp.tgx))) ?_
      intro rejected _
      refine AllE.bind (Q := fun pair => pair = (fault, descriptor)) ?_ ?_
      · refine AllE.ite ?_ ?_
        · intro _
          refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkAD)) fun _ _ => ?_
          refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkTTW)) fun _ _ => ?_
          refine AllE.bind (Q := fun _ => True) (AllE.map _ (AllE.lift (AllS.ofFrameOk (FrameOk.unkBits 64)))) fun _ _ => ?_
          exact AllE.throw_bind (InnerFault.addressSize good).innerGoal
        · intro _
          exact AllE.pure rfl
      · intro pair eq
        subst pair
        exact AllE.pure ⟨rfl, good, level.symm ▸ onTable rfl⟩
    | DescriptorType_Leaf =>
      refine AllE.bind (AllE.lift (frameValues
        (S1WF.ArmFull.Functions.AArch64_S1NextWalkStateLeaf 64 ws mr .Regime_EL20 acc.ss wp descriptor)
        (nextLeaf64_level ws mr .Regime_EL20 acc.ss wp descriptor d128))) ?_
      intro next level
      exact AllE.pure ⟨rfl, good, level.symm ▸ currentLevel⟩
    | DescriptorType_Invalid =>
      refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkAD)) fun _ _ => ?_
      refine AllE.bind (AllE.lift (AllS.ofFrameOk FrameOk.unkTTW)) fun _ _ => ?_
      refine AllE.bind (Q := fun _ => True) (AllE.map _ (AllE.lift (AllS.ofFrameOk (FrameOk.unkBits 64)))) fun _ _ => ?_
      exact AllE.throw_bind (InnerFault.translation good).innerGoal
  · rintro ⟨nextAddress, nextFault, updated, skipped, nextWalk⟩ ⟨same, safe, level⟩
    dsimp only at same safe level ⊢
    subst updated
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact AllE.pure ⟨⟨safe.innerGoal.1, safe.innerGoal.2, level⟩, trivial⟩

private theorem s1CasLoop64_haftOff_shape (base : State) (wp : S1TTWParams) (va : BitVec 64)
    (acc : AccessDescriptor) (table : FullAddress) (ad : AddressDescriptor) (root : TTWState)
    (mr : Bool) (fuel : Nat) (values : InnerTup) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1)
    (initial : InnerInv acc values) :
    AllE base (InnerInv acc) (WalkGoal acc)
      (sailUntilFuelM fuel (s1_loop0_condition 64) values
        (s1_loop0_body wp va .Regime_EL20 acc 64 table ad root mr)) := by
  refine AllE.mono (AllE.until (J := fun _ => True) fuel initial ?_ ?_) (fun _ h => h.1)
    (fun _ h => h)
  · intro vals valid
    exact s1Inner64_haftOff_allE base wp va acc table ad root mr vals d128 haft valid
  · rintro ⟨aligned, a, d, k, f, nd, sa, sf, skl, st⟩
    exact AllE.pure trivial


public section

/-- Invariant on the CAS loop state
`(aligned, descaddress, descriptor, desctype, fault, new_descriptor, s1aarch64, s2fault, skl, walkstate)`. -/
def CasInv (acc : AccessDescriptor) {N : Nat}
    (y : Bool × FullAddress × BitVec N × DescriptorType × FaultRecord × BitVec N × Bool × FaultRecord ×
      BitVec 2 × TTWState) : Prop :=
  ShapeOK acc y.2.2.2.2.1 ∧ LevelOK y.2.2.2.2.1.level ∧ LevelOK y.2.2.2.2.2.2.2.2.2.level

/-- The 64-bit, HAFT-off CAS loop keeps the walk's fault shape and levels; every early return meets
`WalkGoal`. Same argument order as surge-stageb's checked `s1CasLoop64_haftOff_shape`
(below); its private `InnerInv` is `CasInv` at `N = 64`. -/
theorem s1CasLoop64_shape (base : State) (wp : S1TTWParams) (va : BitVec 64) (acc : AccessDescriptor)
    (descaddr : FullAddress) (walkaddress : AddressDescriptor) (ws : TTWState) (b : Bool) (n : Nat)
    (x0 : Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × BitVec 64 × Bool × FaultRecord ×
      BitVec 2 × TTWState) (d128 : wp.d128 = 0#1) (haft : wp.haft = 0#1) (inv0 : CasInv acc x0) :
    AllE base (CasInv acc) (WalkGoal acc)
      (sailUntilFuelM n (s1_loop0_condition 64) x0
        (s1_loop0_body wp va .Regime_EL20 acc 64 descaddr walkaddress ws b)) :=
  s1CasLoop64_haftOff_shape base wp va acc descaddr walkaddress ws b n x0 d128 haft inv0


end

end IsaWitness.Std.UserView.Decode.CacheWalk
