/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryDataScope
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteMemoryCallGlue

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.UserView.RegisterAgreement
open IsaWitness.Std.UserView.ConcreteMemoryPhysicalOutcome
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

public section

def Agreement {α : Type} (p : SailM α) := ActionRequires ConcreteMemoryDataScope.reads p

theorem fromRequires {α : Type} {p : SailM α}
    (h : ActionRequires ConcreteMemoryDataScope.reads p) : Agreement p := h

theorem toRequires {α : Type} {p : SailM α}
    (h : Agreement p) : ActionRequires ConcreteMemoryDataScope.reads p := h

theorem closed : ClosedRL (Agree ConcreteMemoryDataScope.reads) @Agreement :=
  actionRequires_closed ConcreteMemoryDataScope.reads

theorem translationIn (l : Loc) (h : l ∈ ConcreteTranslationScope.reads) : l ∈
    ConcreteMemoryDataScope.reads :=
  List.mem_append_left _ h

theorem pstateIn (l : Loc) (h : l ∈ Mem.CallFootprintCore.allPStateLocs) :
    l ∈ ConcreteMemoryDataScope.reads := translationIn l (ConcreteTranslationAgreement.pstateIn l h)

theorem useTranslation {α : Type} {p : SailM α}
    (h : ConcreteTranslationAgreement.Agreement p) : Agreement p := by
  show ActionRequires ConcreteMemoryDataScope.reads _
  unfold ActionRequires
  intro V mem
  exact actionRequires_run (ConcreteTranslationAgreement.toRequires h)
    (fun l hl => mem l (translationIn l hl))

private theorem entryIn (l : Loc) (h : l ∈ ExceptionEntryAgreement.reads) : l ∈
    ConcreteMemoryDataScope.reads :=
  translationIn l (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_append_right _ h))))

private theorem debugIn (l : Loc) (h : l ∈ ExceptionDebugAgreement.enableReads) : l ∈
    ConcreteMemoryDataScope.reads :=
  entryIn l (List.mem_append_left _ (List.mem_append_left _ h))

theorem gprIn (i : Fin 31) : Loc.gpr i ∈ ConcreteMemoryDataScope.reads :=
  ExceptionDebugAgreement.coversVectors (fun l h => debugIn l h) _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem brbeIn (l : Loc) (h : l ∈ ExceptionBrbeAgreement.enableReads) : l ∈
    ConcreteMemoryDataScope.reads :=
  entryIn l (List.mem_append_left _ (List.mem_append_right _ h))

theorem pmuIn (l : Loc) (h : l ∈ ExceptionPmuAgreement.enableReads) : l ∈
    ConcreteMemoryDataScope.reads :=
  entryIn l (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h)))

theorem Leaf.ArmFull.Functions.AArch64_TakeException (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) : Agreement (AArch64_TakeException el rec ret off) := by
  show ActionRequires ConcreteMemoryDataScope.reads _
  unfold ActionRequires
  intro V mem
  exact ExceptionEntryAgreement.takeException_agreement (fun l h => mem l (entryIn l h)) el rec ret
      off

theorem Leaf.ArmFull.Functions.write_gpr (idx : Nat) (value : BitVec 64) :
    Agreement (write_gpr idx value) := by
  show ActionRequires ConcreteMemoryDataScope.reads _
  unfold ActionRequires
  intro V _
  exact ExceptionVectorAgreement.gprWrite idx value

theorem Leaf.ArmFull.Functions.write_gpr_bits (idx hi lo : Nat) (value : BitVec (hi - lo + 1)) :
    Agreement (write_gpr_bits idx hi lo value) := by
  show ActionRequires ConcreteMemoryDataScope.reads _
  unfold ActionRequires
  intro V mem
  exact ExceptionVectorAgreement.gprWriteBits (fun i => mem _ (gprIn i)) idx hi lo value

theorem Leaf.ArmFull.Functions.FailTransaction (cause : TMFailure) (retry : Bool) :
    Agreement (FailTransaction cause retry) := by
  show ActionRequires ConcreteMemoryDataScope.reads _
  unfold ActionRequires
  intro V mem
  exact failTransactionFull_agreement
      (ExceptionDebugAgreement.coversTxn (fun l h => mem l (debugIn l h)))
    cause retry false _

private theorem physRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) : Agreement (PhysMemRead ad n acc info) :=
  useTranslation (ConcreteTranslationAgreement.Leaf.ArmFull.Functions.PhysMemRead ad n acc info)

private theorem physWrite (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) (data : BitVec (8 * n)) :
    Agreement (PhysMemWrite ad n acc info data) :=
  useTranslation
      (ConcreteTranslationAgreement.Leaf.ArmFull.Functions.PhysMemWrite ad n acc info data)

theorem bindReadMap {β γ : Type} {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {info : Option TranslationInfo} {f : PhysMemRetStatus × BitVec (8 * n) → PhysMemRetStatus × β}
    {next : PhysMemRetStatus × β → SailM γ} (fStatus : ∀ a, (f a).1 = a.1)
    (hnext : ∀ st data, st.statuscode = .Fault_None → Agreement (next (st, data))) :
    Agreement ((f <$> PhysMemRead ad n acc info) >>= next) := by
  apply fromRequires
  refine scopedBindOnSuccess
      (successMap (Q := fun r : PhysMemRetStatus × β => r.1.statuscode = .Fault_None)
       (readStatus ad n acc info) ?_) ?_ ?_
  · intro a hs
    change (f a).1.statuscode = .Fault_None
    rw [fStatus, hs]
  · exact toRequires (mapG closed f _ (physRead ad n acc info))
  · intro a hs
    exact toRequires (hnext a.1 a.2 hs)

theorem bindRead {γ : Type} {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {info : Option TranslationInfo} {next : PhysMemRetStatus × BitVec (8 * n) → SailM γ}
    (hnext : ∀ st data, st.statuscode = .Fault_None → Agreement (next (st, data))) :
    Agreement (PhysMemRead ad n acc info >>= next) := by
  apply fromRequires
  refine scopedBindOnSuccess (readStatus ad n acc info) (toRequires (physRead ad n acc info)) ?_
  intro a hs
  exact toRequires (hnext a.1 a.2 hs)

theorem bindWrite {γ : Type} {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {info : Option TranslationInfo} {data : BitVec (8 * n)}
    {next : PhysMemRetStatus → SailM γ}
    (hnext : ∀ st, st.statuscode = .Fault_None → Agreement (next st)) :
    Agreement (PhysMemWrite ad n acc info data >>= next) :=
  fromRequires (scopedBindOnSuccess (writeStatus ad n acc info data)
    (toRequires (physWrite ad n acc info data)) (fun st h => toRequires (hnext st h)))

private theorem noFaultOfStatus (st : PhysMemRetStatus) (h : st.statuscode = .Fault_None) :
    IsFault__2 st = false := by
  unfold IsFault__2
  rw [h]
  rfl

open Lean Elab Tactic Meta in
elab "physical_bind " physical:ident underMap:(" under_map")? : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let (_, action, isRun) ← goalProgram target
  unless !isRun && action.getAppFn.isConstOf ``Bind.bind do
    throwError "not a Sail bind"
  let args := action.getAppArgs
  let first := args[args.size - 2]!.consumeMData.headBeta
  let first ← if underMap.isSome then do
    unless first.getAppFn.isConstOf ``Functor.map do throwError "not a mapped access"
    pure first.getAppArgs.back!.consumeMData.headBeta
  else pure first
  let expected ← resolveGlobalConstNoOverload physical
  unless first.getAppFn.isConstOf expected do
    throwError "bind does not start with {expected}"

open Lean Elab Tactic Meta in
elab "use_translation_leaf" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let (_, action, _) ← goalProgram target
  let some head := action.getAppFn.constName? | throwError "no model head"
  let proof := `IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf ++ head
  unless (← getEnv).contains proof do throwError "no translation leaf for {head}"
  evalTactic
      (← `(tactic|
        apply useTranslation;
        ev_known_i IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf))

macro "memory_call_step" : tactic => `(tactic| repeat'
  first
  | (physical_bind PhysMemRead under_map; refine bindReadMap (fun a => by cases a; rfl) ?_; intro
      st data hs; simp only [noFaultOfStatus st hs, Bool.false_eq_true, ite_false])
  | (physical_bind PhysMemRead; refine bindRead ?_;
      intro st data hs; simp only [noFaultOfStatus st hs, Bool.false_eq_true, ite_false])
  | (physical_bind PhysMemWrite; refine bindWrite ?_;
      intro st hs; simp only [noFaultOfStatus st hs, Bool.false_eq_true, ite_false])
  | (ev_head __IMPDEF_boolean; unfold __IMPDEF_boolean ImpDefBool;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head __IMPDEF_integer; unfold __IMPDEF_integer ImpDefInt;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head __IMPDEF_bits; unfold __IMPDEF_bits ImpDefBits;
      simp (config := {decide := true}) only [↓reduceIte])
  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg
                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);
      apply fromRequires;
      raw_register_with pstate_subset pstateIn resolving
      (first | exact List.mem_append_right _ (by decide)
             | exact List.mem_append_left _ (List.mem_append_right _ (by decide))
             | exact brbeIn _ (List.mem_append_left _ (List.mem_append_right _ (by decide)))
             | exact pmuIn _ (List.mem_append_right _ (by decide))
             | exact gprIn _
             | decide))
  | rl_heads closed resolving (intro _ _ _; rfl)
  | ev_known_i IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  | use_translation_leaf
  | (ev_head ArmFull.assert; exact IsaWitness.Std.Kit.Closure.RL.assertG closed _ _)
  | ev_unfold_head
  | rl_prims closed resolving (intro _ _ _; rfl)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

end

end IsaWitness.Std.UserView.ConcreteMemoryCallGlue
