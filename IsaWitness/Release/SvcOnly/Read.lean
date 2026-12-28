/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.CallRun
public import IsaWitness.Release.Export.ReadCalls
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
public import IsaWitness.ModelIface.Arch.Export.UserEntryFlags

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Release.Instruction.Lanes

set_option autoImplicit false
namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem runOK2_map {I J E I' J' E' : State → Prop} {α : Type}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 I J E r) (hi : ∀ t, I t → I' t) (hj : ∀ t, J t → J' t)
    (he : ∀ t, E t → E' t) : RunOK2 I' J' E' r := by
  cases r with
  | ok _ t => exact hi t h
  | error e t =>
    cases e with
    | User e =>
      refine ⟨h.1, ?_⟩
      have ho := h.2
      split
      · rename_i ht; rw [ite_eq_left ht] at ho; exact he t ho
      · rename_i ht; rw [ite_eq_right ht] at ho; exact hj t ho
    | _ => exact h

theorem readTerminal_nonSvc {u t : State} (h : ReadTerminal u t) : NonSvcExit t := by
  obtain ⟨ep, _, el, rec, entry, lvl, ty, _, ht, hr⟩ := h
  exact fun _ => ⟨ep, esr_ne_svc_of_receipt (lvl.imp_right Or.inl)
    (by rw [ty]; intro h; cases h) (by rw [ty]; intro h; cases h)
    (by rw [ty]; intro h; cases h) ht hr⟩

theorem read_nonSvcCalls {W : Footprint} {sX : State} (back : DataMemoryBacked sX)
    (mem : Mem.Store.MemPremises sX) : NonSvcCalls W [.read] sX := by
  have leaves := s3V2Leaves_of_remaining
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | read va n acc =>
      have q : PartTakenQ u (.mem (.read va n acc)) := hq.scope
      have hp := leaves.memReadPremise_of_readQ_any (va := va) back mem hi (readQ_of q)
      have res := ReadCalls.readFrame hi hp
      have ok : RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit (Mem_read va n acc u) :=
        runOK2_map res (fun _ h => h.1) (fun _ h => h.elim) (fun _ => readTerminal_nonSvc)
      exact ⟨fun _ => ok, fun _ => runOK2_execInvW_to_execW ok⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
