/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteTranslationScope
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteTranslationAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.RegisterAgreement IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

def Agreement {α : Type} (p : SailM α) := ActionRequires ConcreteTranslationScope.reads p

theorem fromRequires {α : Type} {p : SailM α}
    (h : ActionRequires ConcreteTranslationScope.reads p) : Agreement p := h

theorem toRequires {α : Type} {p : SailM α}
    (h : Agreement p) : ActionRequires ConcreteTranslationScope.reads p := h

theorem closed : ClosedRL (Agree ConcreteTranslationScope.reads) @Agreement :=
  actionRequires_closed ConcreteTranslationScope.reads

private theorem abortIn (l : Loc) (h : l ∈ ExceptionAbortAgreement.reads) : l ∈
    ConcreteTranslationScope.reads :=
  List.mem_append_left _ (List.mem_append_left _ h)

private theorem descriptorIn (l : Loc) (h : l ∈ ConcreteMemoryDescriptorAgreement.reads) :
    l ∈ ConcreteTranslationScope.reads := List.mem_append_left _ (List.mem_append_right _ h)

theorem pstateIn (l : Loc) (h : l ∈ Mem.CallFootprintCore.allPStateLocs) :
    l ∈ ConcreteTranslationScope.reads := descriptorIn l
  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

private theorem use {α : Type} {p : SailM α} {rs : List Loc}
    (h : ActionRequires rs p) (hr : ∀ l ∈ rs, l ∈ ConcreteTranslationScope.reads) : Agreement p :=
      by
  show ActionRequires ConcreteTranslationScope.reads _
  unfold ActionRequires
  intro V hs
  exact actionRequires_run h (fun l hl => hs l (hr l hl))

theorem Leaf.ArmFull.Functions.AArch64_Abort (va : BitVec 64) (f : FaultRecord) :
    Agreement (AArch64_Abort va f) := use (ExceptionAbortAgreement.abort va f) abortIn

theorem Leaf.ArmFull.Functions.PhysMemRead (ad : AddressDescriptor) (n : Nat)
    (acc : AccessDescriptor)
    (info : Option TranslationInfo) : Agreement (PhysMemRead ad n acc info) :=
  use (ConcreteMemoryDescriptorAgreement.physRead ad n acc info) descriptorIn

theorem Leaf.ArmFull.Functions.PhysMemWrite (ad : AddressDescriptor) (n : Nat)
    (acc : AccessDescriptor)
    (info : Option TranslationInfo) (data : BitVec (8 * n)) : Agreement
        (PhysMemWrite ad n acc info data) :=
  use (ConcreteMemoryPhysicalAgreement.physMemWrite ad n acc info data)
    (fun l h => descriptorIn l (List.mem_append_right _ h))

theorem Leaf.ArmFull.Functions.CreateAccDescGPR (op : MemOp) (nt p tc : Bool) :
    Agreement (CreateAccDescGPR op nt p tc) :=
  use (ConcreteMemoryDescriptorAgreement.descriptor op nt p tc) descriptorIn

theorem rawRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    Agreement (show SailM _ from PreSail.sail_mem_read req) := by
  show ActionRequires ConcreteTranslationScope.reads _
  unfold ActionRequires
  intro V _
  exact ConcreteMemoryPhysicalAgreement.physical_read_agreement req

theorem rawWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    Agreement (show SailM _ from PreSail.sail_mem_write req) := by
  show ActionRequires ConcreteTranslationScope.reads _
  unfold ActionRequires
  intro V _
  exact ConcreteMemoryPhysicalAgreement.physical_write_agreement req

theorem Leaf.ArmFull.Functions.NewAccDesc (acc : AccessType) : Agreement (NewAccDesc acc) :=
  use (ConcreteMemoryDescriptorAgreement.newDescriptor acc) descriptorIn

theorem Leaf.ArmFull.Functions.GenMPAMatEL (acc : AccessType) (el : BitVec 2) :
    Agreement (GenMPAMatEL acc el) :=
      use (ConcreteMemoryDescriptorAgreement.mpamAtEL acc el) descriptorIn

private theorem debugIn (l : Loc) (h : l ∈ ExceptionDebugAgreement.enableReads) :
    l ∈ ConcreteTranslationScope.reads := abortIn l (List.mem_cons_of_mem _
  (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))))

theorem Leaf.ArmFull.Functions.Halt__1 (reason : BitVec 6) (async : Bool) :
    Agreement (Halt__1 reason async) := by
  show ActionRequires ConcreteTranslationScope.reads _
  unfold ActionRequires
  intro V mem
  exact ExceptionDebugAgreement.haltExecution (fun l h => mem l (debugIn l h)) reason async

theorem Leaf.ArmFull.Functions.Halt (reason : BitVec 6) : Agreement (Halt reason) :=
  Leaf.ArmFull.Functions.Halt__1 reason false

theorem rawPstate : Agreement (ArmFull.readReg Register.PSTATE : SailM ProcState) :=
  pstateRead pstateIn

macro "translation_step" : tactic => `(tactic| repeat'
  first
  | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_mem_read; exact rawRead _)
  | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_mem_write; exact rawWrite _)
  | (ev_head __IMPDEF_boolean; unfold __IMPDEF_boolean ImpDefBool;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head __IMPDEF_integer; unfold __IMPDEF_integer ImpDefInt;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head ArmFull.readReg; exact rawPstate)
  | (ev_head __IMPDEF_bits; unfold __IMPDEF_bits ImpDefBits;
      simp (config := {decide := true}) only [↓reduceIte])
  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg
                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);
      apply fromRequires;
      raw_register_with pstate_subset pstateIn resolving
        (first | exact List.mem_append_right _ (by decide)
               | exact List.mem_append_left _ (List.mem_append_right _ (by decide))
               | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
               | decide))
  | rl_heads closed resolving (intro _ _ _; rfl)
  | ev_known_i IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf
  | (ev_head ArmFull.assert; exact IsaWitness.Std.Kit.Closure.RL.assertG closed _ _)
  | ev_unfold_head
  | rl_prims closed resolving (intro _ _ _; rfl)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

end

end IsaWitness.Std.UserView.ConcreteTranslationAgreement
