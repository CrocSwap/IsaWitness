/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Projection.Internal.RegisterAgreement
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteMemoryPhysicalAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.UserView.RegisterAgreement
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

private theorem writeByte_agreement {V : List Loc} (addr : Nat) (byte : BitVec 8) :
    ActionAgreement V SameNonRegs (PreSail.writeByte addr byte : SailM PUnit) := by
  intro s t ha hm
  exact ⟨rfl, ha, @congrArg State State { s with regs := t.regs } t
    (fun u => { u with mem := u.mem.insert addr byte }) hm⟩

private theorem readByte_agreement {V : List Loc} (addr : Nat) :
    ActionAgreement V SameNonRegs (PreSail.readByte addr : SailM (BitVec 8)) := by
  intro s t ha hm
  have he : s.mem.get? addr = t.mem.get? addr :=
    @congrArg State _ { s with regs := t.regs } t (fun u => u.mem.get? addr) hm
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, he]
  cases t.mem.get? addr <;> exact ⟨rfl, ha, hm⟩

private theorem writeList_agreement {V : List Loc} (bytes : List (Nat × BitVec 8)) :
    ActionAgreement V SameNonRegs
      (bytes.forM (fun (addr, byte) => PreSail.writeByte addr byte) : SailM PUnit) := by
  induction bytes with
  | nil => exact ActionAgreement.pure _
  | cons head tail ih =>
    obtain ⟨addr, byte⟩ := head
    exact ActionAgreement.bind (writeByte_agreement addr byte) (fun _ => ih)

private theorem writeBytes_agreement {V : List Loc} {n : Nat} (addr : Nat) (word : BitVec (8 * n)) :
    ActionAgreement V SameNonRegs (PreSail.writeBytes addr word : SailM Bool) := by
  unfold PreSail.writeBytes
  exact ActionAgreement.bind (writeList_agreement _) (fun _ => ActionAgreement.pure true)

private theorem readBytes_agreement {V : List Loc} (n addr : Nat) :
    ActionAgreement V SameNonRegs (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool))
        :=
      by
  induction n generalizing addr with
  | zero => exact ActionAgreement.pure _
  | succ n ih =>
    cases n with
    | zero => exact ActionAgreement.bind (readByte_agreement addr) (fun _ => ActionAgreement.pure _)
    | succ n =>
      unfold PreSail.readBytes
      exact ActionAgreement.bind (readByte_agreement addr)
        (fun _ => ActionAgreement.bind (ih (addr + 1)) (fun ret => by
          cases ret
          exact ActionAgreement.pure _))

theorem physical_read_agreement {V : List Loc} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ActionAgreement V SameNonRegs (show SailM _ from PreSail.sail_mem_read req) := by
  unfold PreSail.sail_mem_read
  refine ActionAgreement.bind ((agreeClosed V).logEvent _) (fun _ => ?_)
  exact ActionAgreement.bind (readBytes_agreement n req.pa.toNat) (fun _ => ActionAgreement.pure _)

theorem physical_write_agreement {V : List Loc} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ActionAgreement V SameNonRegs (show SailM _ from PreSail.sail_mem_write req) := by
  unfold PreSail.sail_mem_write
  refine ActionAgreement.bind ((agreeClosed V).logEvent _) (fun _ => ?_)
  cases req.value with
  | none =>
    exact ActionAgreement.bind (ActionAgreement.pure true) (fun _ => ActionAgreement.pure _)
  | some v =>
    exact ActionAgreement.bind (writeBytes_agreement req.pa.toNat v)
        (fun _ => ActionAgreement.pure _)

@[expose] def reads : List Loc :=
  [.bBitVec_32 .GICC_CTLR, .bOption_InterruptID .__GIC_Pending, .bOption_InterruptID .__GIC_Active]

def Agreement {α : Type} (p : SailM α) := ActionRequires reads p

private theorem closed (ls : List Loc) : ClosedRL (Agree ls)
    (fun {α : Type} (p : SailM α) => ActionRequires ls p) :=
  actionRequires_closed ls

private theorem transportRead {reads : List Loc} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ActionRequires reads (show SailM _ from PreSail.sail_mem_read req) := by
  unfold ActionRequires
  intro V _
  exact physical_read_agreement req

private theorem transportWrite {reads : List Loc} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    ActionRequires reads (show SailM _ from PreSail.sail_mem_write req) := by
  unfold ActionRequires
  intro V _
  exact physical_write_agreement req

macro "physical_step" ls:term:max : tactic => `(tactic| repeat'
  first
  | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_mem_read; exact transportRead _)
  | (ev_head PreSail.sail_mem_write; exact transportWrite _)
  | raw_register pstate_subset (by fail "PSTATE requires a typed call read footprint")
  | rl_heads (closed $ls) resolving (intro _ _ _; rfl)
  | ev_known_i IsaWitness.Std.UserView.ConcreteMemoryPhysicalAgreement.Leaf
  | rl_prims (closed $ls) resolving (intro _ _ _; rfl)
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem Leaf.ArmFull.Functions.__GIC_AcknowledgeInterrupt (u : Unit) :
    Agreement (__GIC_AcknowledgeInterrupt u) := by
  cases u
  unfold _root_.ArmFull.Functions.__GIC_AcknowledgeInterrupt
  physical_step reads

theorem Leaf.ArmFull.Functions.__GIC_ClearActiveInterrupt (id : BitVec 32) :
    Agreement (__GIC_ClearActiveInterrupt id) := by
  unfold _root_.ArmFull.Functions.__GIC_ClearActiveInterrupt
  physical_step reads

theorem writeGic (offset : BitVec 16) (data : BitVec 32) :
    Agreement (__WriteGIC offset data) := by
  unfold __WriteGIC
  physical_step reads

private theorem readsIn {scope : List Loc} (mem : ∀ l ∈ reads, l ∈ scope)
    {α : Type} {p : SailM α} (h : Agreement p) : ActionRequires scope p := by
  unfold ActionRequires
  intro V subs
  exact actionRequires_run h (fun l hl => subs l (mem l hl))

theorem gicRam {scope : List Loc}
    (desc : ActionRequires scope (CreateAccDescGPR .MemOp_LOAD false true false))
    (offset : BitVec 16) : ActionRequires scope (gic_read_ram offset) := by
  unfold gic_read_ram
  refine (closed scope).bind _ _ desc (fun _ => ?_)
  physical_step scope

theorem readGic {scope : List Loc} (mem : ∀ l ∈ reads, l ∈ scope)
    (desc : ActionRequires scope (CreateAccDescGPR .MemOp_LOAD false true false))
    (offset : BitVec 16) : ActionRequires scope (__ReadGIC offset) := by
  unfold __ReadGIC
  repeat'
    first
    | (ev_head gic_read_ram; exact gicRam desc _)
    | (ev_head __GIC_AcknowledgeInterrupt;
        exact readsIn mem (Leaf.ArmFull.Functions.__GIC_AcknowledgeInterrupt _))
    | (ev_head ArmFull.readReg; exact
        wholeRead (.bBitVec_32 .GICC_CTLR) Register.GICC_CTLR (mem _ (by decide)) (fun _ _ => rfl))
    | rl_heads (closed scope) resolving (intro _ _ _; rfl)
    | rl_prims (closed scope) resolving (intro _ _ _; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem physMemRead {scope : List Loc} (mem : ∀ l ∈ reads, l ∈ scope)
    (descriptor : ActionRequires scope (CreateAccDescGPR .MemOp_LOAD false true false))
    (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) (info : Option TranslationInfo) :
    ActionRequires scope (PhysMemRead ad n acc info) := by
  unfold PhysMemRead
  repeat'
    first
    | (ev_head __ReadGIC; exact readGic mem descriptor _)
    | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_mem_read; exact transportRead _)
    | rl_heads (closed scope) resolving (intro _ _ _; rfl)
    | rl_prims (closed scope) resolving (intro _ _ _; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem physMemWrite (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) (data : BitVec (8 * n)) :
    ActionRequires reads (PhysMemWrite ad n acc info data) := by
  unfold PhysMemWrite
  repeat'
    first
    | (ev_head __WriteGIC; exact writeGic _ _)
    | (ev_head PreSail.sail_mem_write; exact transportWrite _)
    | rl_heads (closed reads) resolving (intro _ _ _; rfl)
    | rl_prims (closed reads) resolving (intro _ _ _; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])


end
end IsaWitness.Std.UserView.ConcreteMemoryPhysicalAgreement
