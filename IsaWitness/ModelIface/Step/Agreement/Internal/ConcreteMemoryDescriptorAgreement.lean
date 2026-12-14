/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryPhysicalAgreement
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteMemoryDescriptorAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.UserView.RegisterAgreement
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

@[expose] def reads : List Loc :=
  (regimeReads ++ Mem.CallFootprintCore.allPStateLocs) ++
  [.field .TSTATE, .bBitVec_64 .MPAM0_EL1, .bBitVec_64 .MPAM2_EL2, .bBitVec_64 .MPAMHCR_EL2,
   .bBitVec_64 .MPAMIDR_EL1, .bBitVec_64 .MPAMSM_EL1, .bBitVec_64 .MPAMVPM0_EL2,
   .bBitVec_64 .MPAMVPM1_EL2, .bBitVec_64 .MPAMVPM2_EL2, .bBitVec_64 .MPAMVPM3_EL2,
   .bBitVec_64 .MPAMVPM4_EL2, .bBitVec_64 .MPAMVPM5_EL2, .bBitVec_64 .MPAMVPM6_EL2,
   .bBitVec_64 .MPAMVPM7_EL2, .bBitVec_64 .MPAMVPMV_EL2, .bBitVec_64 ._MPAM1_EL1,
   .bBitVec_64 ._MPAM3_EL3] ++ ConcreteMemoryPhysicalAgreement.reads

def Agreement {α : Type} (p : SailM α) := ActionRequires reads p

private theorem closed : ClosedRL (Agree reads) @Agreement := actionRequires_closed reads

private theorem useRegime {V : List Loc} (mem : ∀ l ∈ reads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V := fun l hl =>
  mem l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hl)))

private theorem pstateIn (l : Loc) (hl : l ∈ Mem.CallFootprintCore.allPStateLocs) :
    l ∈ reads := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    Agreement (IsFeatureImplemented f) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem Leaf.ArmFull.Functions.HaveEL (el : BitVec 2) : Agreement (HaveEL el) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) : Agreement (EL2Enabled u) := by
  cases u
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useRegime mem)

theorem Leaf.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) :
    Agreement (ELUsingAArch32 el) := by
  show ActionRequires reads _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useRegime mem) el

private theorem smcuLiteral :
    __IMPDEF_boolean "Shared SMCU" = (pure true : SailM Bool) := by
  funext s
  unfold __IMPDEF_boolean ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]

private theorem mpamPrecedenceLiteral :
    __IMPDEF_boolean "MPAMSM_EL1 label precedence" = (pure true : SailM Bool) := by
  funext s
  unfold __IMPDEF_boolean ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]

private theorem secureOnlyLiteral :
    __IMPDEF_boolean "Secure-only implementation" = (pure true : SailM Bool) := by
  funext s
  unfold __IMPDEF_boolean ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]

macro "descriptor_step" : tactic => `(tactic| repeat'
  first
  | (ev_head __IMPDEF_boolean;
      first | rw [smcuLiteral] | rw [mpamPrecedenceLiteral] | rw [secureOnlyLiteral])
  | raw_register pstate_subset pstateIn
  | rl_heads closed resolving (intro _ _ _; rfl)
  | ev_known_i IsaWitness.Std.UserView.ConcreteMemoryDescriptorAgreement.Leaf
  | rl_prims closed resolving (intro _ _ _; rfl)
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

#scoped_call_slice ArmFull.Functions.CreateAccDescGPR using Agreement
  as IsaWitness.Std.UserView.ConcreteMemoryDescriptorAgreement.Leaf
  reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.HasArchVersion]
  take 70 by descriptor_step

theorem physMemRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) : Agreement (PhysMemRead ad n acc info) :=
  ConcreteMemoryPhysicalAgreement.physMemRead (fun _ h => List.mem_append_right _ h)
    (Leaf.ArmFull.Functions.CreateAccDescGPR .MemOp_LOAD false true false) ad n acc info

theorem descriptor (memop : MemOp) (nontemporal privileged tagchecked : Bool) :
    ActionRequires reads (CreateAccDescGPR memop nontemporal privileged tagchecked) :=
  Leaf.ArmFull.Functions.CreateAccDescGPR memop nontemporal privileged tagchecked

theorem physRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) : ActionRequires reads (PhysMemRead ad n acc info) :=
  physMemRead ad n acc info

theorem newDescriptor (acc : AccessType) : ActionRequires reads (NewAccDesc acc) :=
  Leaf.ArmFull.Functions.NewAccDesc acc

theorem mpamAtEL (acc : AccessType) (el : BitVec 2) : ActionRequires reads (GenMPAMatEL acc el) :=
  Leaf.ArmFull.Functions.GenMPAMatEL acc el


end
end IsaWitness.Std.UserView.ConcreteMemoryDescriptorAgreement
