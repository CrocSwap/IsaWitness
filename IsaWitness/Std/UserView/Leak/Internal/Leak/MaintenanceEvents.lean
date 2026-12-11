/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.Model.Closure.Events

public section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

set_option autoImplicit false

/-- Every result, including a reached error, appends only non-maintenance
events. The witness is tied to the actual event suffix. -/
@[irreducible] def MaintFreeRun {α : Type} (action : SailM α) : Prop :=
  ∀ s : State, ∃ delta, (resultState (action s)).events.toList = s.events.toList ++ delta ∧
    maintTrace delta = []

theorem MaintFreeRun.of_events_eq {α : Type} (action : SailM α)
    (same : ∀ s, (resultState (action s)).events = s.events) : MaintFreeRun action := by
  unfold MaintFreeRun
  intro s
  exact ⟨[], by rw [same, List.append_nil], rfl⟩

theorem MaintFreeRun.delta {α : Type} {action : SailM α} (free : MaintFreeRun action) (s : State) :
    maintTrace (eventDelta s (resultState (action s))) = [] := by
  unfold MaintFreeRun at free
  obtain ⟨delta, log, empty⟩ := free s
  rw [eventDelta_of_append log, empty]

private theorem mt_pure {α : Type} (a : α) : MaintFreeRun (pure a : SailM α) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_throw {α : Type} (reason : Sail.Error exception) :
    MaintFreeRun (EStateM.throw reason : SailM α) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_bind {α β : Type} (a : SailM α) (next : α → SailM β)
    (first : MaintFreeRun a) (later : ∀ v, MaintFreeRun (next v)) :
    MaintFreeRun (a >>= next) := by
  unfold MaintFreeRun at first later ⊢
  intro s
  obtain ⟨firstEvents, before, beforeFree⟩ := first s
  simp only [Bind.bind, EStateM.bind]
  revert before
  cases a s with
  | error e t => intro before; exact ⟨firstEvents, before, beforeFree⟩
  | ok value t =>
    intro before
    obtain ⟨laterEvents, after, afterFree⟩ := later value t
    refine ⟨firstEvents ++ laterEvents, ?_, ?_⟩
    · change t.events.toList = s.events.toList ++ firstEvents at before
      rw [after, before, List.append_assoc]
    · rw [maintTrace_append, beforeFree, afterFree]
      rfl

private theorem mt_tryCatch {α : Type} (a : SailM α) (recover : Sail.Error exception → SailM α)
    (first : MaintFreeRun a) (later : ∀ e, MaintFreeRun (recover e)) :
    MaintFreeRun (EStateM.tryCatch a recover) := by
  unfold MaintFreeRun at first later ⊢
  intro s
  obtain ⟨firstEvents, before, beforeFree⟩ := first s
  simp only [EStateM.tryCatch]
  revert before
  cases a s with
  | ok value t => intro before; exact ⟨firstEvents, before, beforeFree⟩
  | error reason t =>
    intro before
    change ∃ delta, (resultState (recover reason t)).events.toList = s.events.toList ++ delta ∧
      maintTrace delta = []
    obtain ⟨laterEvents, after, afterFree⟩ := later reason t
    refine ⟨firstEvents ++ laterEvents, ?_, ?_⟩
    · change t.events.toList = s.events.toList ++ firstEvents at before
      rw [after, before, List.append_assoc]
    · rw [maintTrace_append, beforeFree, afterFree]
      rfl

private theorem mt_log (e : Event) (free : maintTrace [e] = []) :
    MaintFreeRun (PreSail.logEvent e : SailM Unit) := by
  unfold MaintFreeRun
  intro s
  exact ⟨[e], by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, resultState], free⟩

private theorem mt_readReg {α : Type} (r : RegisterRef Regs α) :
    MaintFreeRun (readReg r : SailM α) := MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_writeReg {α : Type} (r : RegisterRef Regs α) (value : α) :
    MaintFreeRun (writeReg r value : SailM PUnit) := MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_occ (site : Nat) : MaintFreeRun (occLabel site) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_choice (p : Sail.Primitive) (label : ChoiceLabel) :
    MaintFreeRun (PreSail.chooseAt p label : SailM p.reflect) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_readBytes (size address : Nat) :
    MaintFreeRun (PreSail.readBytes size address : SailM _) := by
  apply MaintFreeRun.of_events_eq
  intro s
  rcases PreSail.readBytes_state (ue := exception) size address s with ⟨_, hit⟩ | ⟨_, miss⟩
  · rw [hit]; rfl
  · rw [miss]; rfl

private theorem mt_memRead {n vasize pa_size : Nat} {ts : Type}
    (r : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    MaintFreeRun (PreSail.sail_mem_read r : SailM _) := by
  unfold PreSail.sail_mem_read
  exact mt_bind _ _ (mt_log _ rfl) fun _ =>
    mt_bind _ _ (mt_readBytes _ _) fun _ => mt_pure _

private theorem mt_writeByte (address : Nat) (value : BitVec 8) :
    MaintFreeRun (PreSail.writeByte address value : SailM PUnit) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

private theorem mt_writeList (updates : List (Nat × BitVec 8)) :
    MaintFreeRun (List.forM updates (fun p => PreSail.writeByte p.1 p.2) : SailM PUnit) := by
  induction updates with
  | nil => exact mt_pure _
  | cons write updates ih => exact mt_bind _ _ (mt_writeByte write.1 write.2) fun _ => ih

private theorem mt_writeBytes {n : Nat} (address : Nat) (value : BitVec (8 * n)) :
    MaintFreeRun (PreSail.writeBytes address value : SailM Bool) := by
  unfold PreSail.writeBytes
  exact mt_bind _ _ (mt_writeList _) fun _ => mt_pure _

private theorem mt_memWrite {n vasize pa_size : Nat} {ts : Type}
    (r : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    MaintFreeRun (PreSail.sail_mem_write r : SailM _) := by
  unfold PreSail.sail_mem_write
  refine mt_bind _ _ (mt_log _ rfl) (fun _ => ?_)
  dsimp only
  split
  · exact mt_bind _ _ (mt_writeBytes _ _) (fun _ => mt_pure _)
  · exact mt_bind _ _ (mt_pure _) (fun _ => mt_pure _)


private def acceptsEvent (event : Event) : Prop := maintTrace [event] = []

private theorem closure : IsaWitness.Std.Kit.Closure.Events.ClosedOnEvents @MaintFreeRun acceptsEvent where
  pure := mt_pure
  bind := mt_bind
  throw := mt_throw
  readReg := mt_readReg
  logEvent := mt_log
  occLabel := mt_occ
  chooseAt := mt_choice
  choose _ := MaintFreeRun.of_events_eq _ fun _ => rfl
  memRead := mt_memRead
  memWrite := mt_memWrite
  writeByte := mt_writeByte
  tryCatch := mt_tryCatch

universe u v

private theorem mt_ndrec_symm_const {γ : Sort u} {α : Sort v} {a b : γ}
    (m : α) (h : b = a) : Eq.ndrec_symm (motive := fun _ => α) m h = m := by
  subst h
  rfl

local macro "prove_maint_free" : tactic =>
  `(tactic| repeat' first
    | assumption
    | (ev_head run Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | (ev_head Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto
    | (ev_head ArmFull.writeReg; exact mt_writeReg _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact mt_writeReg _ _)
    | ev_unfold_head
    | exact mt_writeReg _ _
    | events_prims closure
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

#prop_gen ArmFull.Functions.__FetchInstr MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.TakePendingInterrupts MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.Halted MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.EDSCR_read MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.EDSCR_write MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.ThisInstrAddr MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.__CheckForEmulatorTermination MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.__DefaultCond MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.__SetThisInstrDetails MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.SPEPreExecution MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.SPEPostExecution MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.PMUEvent MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.AArch64_ExecutingERETInstr MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.ThisInstrLength MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.AArch32_ITAdvance MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.SSAdvance MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.AArch64_TakePhysicalSErrorException MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.AArch32_TakePhysicalSErrorException MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.AArch64_UndefinedFault MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.UnallocatedA32_Instruction MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.UnallocatedT32_16_Instruction MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

#prop_gen ArmFull.Functions.UnallocatedT32_32_Instruction MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by
  prove_maint_free

private theorem cacheLog_nonempty (op : Arch.cache_op) :
    ¬ MaintFreeRun (PreSail.sail_cache_op op : SailM Unit) := by
  intro free
  let s : State := default
  have observed := free.delta s
  have actual : eventDelta s (resultState ((PreSail.sail_cache_op op : SailM Unit) s)) =
      [.cacheOp op] := by
    apply eventDelta_of_append
    change (s.events.push (.cacheOp op)).toList = s.events.toList ++ [.cacheOp op]
    simp
  rw [actual] at observed
  cases observed

private theorem tlbiLog_nonempty (op : Arch.tlb_op) :
    ¬ MaintFreeRun (PreSail.sail_tlbi op : SailM Unit) := by
  intro free
  let s : State := default
  have observed := free.delta s
  have actual : eventDelta s (resultState ((PreSail.sail_tlbi op : SailM Unit) s)) =
      [.tlbi op] := by
    apply eventDelta_of_append
    change (s.events.push (.tlbi op)).toList = s.events.toList ++ [.tlbi op]
    simp
  rw [actual] at observed
  cases observed

theorem dcZva_maintFree (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (rt : Int) :
    MaintFreeRun (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm rt) :=
  MaintenanceAuto.ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc _ _ _ _ _ _ _


end IsaWitness.Std.Leak
end
