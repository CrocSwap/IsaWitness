/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Step.Shims

/-! Primitive and physical memory operations can return model memory errors without raising SEE. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.Std.UserView.Decode.CacheWalk
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Physical table accesses can fail with a Sail memory error. They never throw a user exception. -/
def noUserTag (_ : ArmFull.exception) : Prop := False

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem readByte_noUser (a : Nat) : NoUserBut noUserTag (PreSail.readByte a : SailM (BitVec 8)) :=
  by
  intro s e t h
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
  cases hx : s.mem.get? a <;> rw [hx] at h <;> cases h

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem readBytes_noUser (n a : Nat) : NoUserBut noUserTag (PreSail.readBytes n a : SailM _) := by
  induction n generalizing a with
  | zero => exact nu_pure _
  | succ n ih =>
    cases n with
    | zero =>
      rw [PreSail.readBytes.eq_2]
      exact nu_bind _ _ (readByte_noUser a) (fun _ => nu_pure _)
    | succ k =>
      rw [PreSail.readBytes.eq_3] <;> try omega
      exact nu_bind _ _ (readByte_noUser a) (fun _ => nu_bind _ _ (ih _) (fun _ => nu_pure _))

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem forM_noUser {α : Type} (xs : List α) (op : α → SailM PUnit)
    (closed : ∀ x, NoUserBut noUserTag (op x)) : NoUserBut noUserTag (List.forM xs op) := by
  induction xs with
  | nil => exact nu_pure _
  | cons x xs ih => exact nu_bind _ _ (closed x) (fun _ => ih)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem writeBytes_noUser {n : Nat} (a : Nat) (val : BitVec (8 * n)) :
    NoUserBut noUserTag (PreSail.writeBytes a val : SailM Bool) := by
  unfold PreSail.writeBytes
  refine nu_bind _ _ (forM_noUser _ _ ?_) (fun _ => nu_pure _)
  intro x
  exact nu_ok _ (fun _ => ⟨_, _, rfl⟩)

open Lean Meta Elab Tactic in
elab "cacheWalkPhysicalSource " stem:ident cuts:(ident)* : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let pred := mkConst ``noUserTag
  let action := target.getAppArgs.back!
  let cache ← IO.mkRef ({} : _root_.Std.HashMap Name Name)
  for cut in cuts do
    let name ← realizeGlobalConstNoOverloadWithInfo cut
    let proof := mkConst name
    let head ← forallTelescope (← inferType proof) fun _ body => pure
        body.getAppArgs.back!.getAppFn.constName!
    cache.modify (·.insert head name)
  let read := mkConst ``PreSail.readBytes
  let readProof ← forallBoundedTelescope (← inferType read) (some 6) fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst ``readBytes_noUser) #[xs[4]!,xs[5]!])
  let write := mkConst ``PreSail.writeBytes
  let writeProof ← forallBoundedTelescope (← inferType write) (some 7) fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst ``writeBytes_noUser) #[xs[2]!,xs[5]!,xs[6]!])
  let proof ← proveCore cache ((← getCurrNamespace) ++ stem.getId) pred action
      #[(read,readProof),(write,writeProof)]
  goal.assign proof
  replaceMainGoal []

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem physicalRead_noUser (desc : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) :
    NoUserBut noUserTag (PhysMemRead desc sz acc info) := by
  unfold PhysMemRead
  cacheWalkPhysicalSource physReadSource


omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem physicalWrite_noUser (desc : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) (val : BitVec (8 * sz)) :
    NoUserBut noUserTag (PhysMemWrite desc sz acc info val) := by
  unfold PhysMemWrite
  cacheWalkPhysicalSource physWriteSource


omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem fetchDescriptor_noUser (ee : BitVec 1) (walk : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (sz : Nat) (info : TranslationInfo) :
    NoUserBut noUserTag (FetchDescriptor ee walk acc fault sz info) := by
  cacheWalkPhysicalSource fetchDescSource physicalRead_noUser

end
end IsaWitness.Std.UserView.Decode.CacheWalk
