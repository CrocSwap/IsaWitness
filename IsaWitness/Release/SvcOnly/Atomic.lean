/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Read
public import IsaWitness.Cycle.Export.S3CallSub

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Instruction.Syndrome
open IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3CallSub
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

variable {x r : State}

theorem atomic_nonSvc {W : Footprint} (hw : WriteFpOK W)
    (a64 : x.regs.PSTATE.nRW = 0#1) (back : DataMemoryBacked x) (hi : ExecInvW W x r)
    {k : Nat} {va : BitVec 64} {cmp op : BitVec k} {ad : AccessDescriptor}
    (args : MemAtomicPremise r va cmp op ad) :
    RunOK2 (ExecInvW W x) (ExecW x) NonSvcExit
      (MemAtomic va cmp op ad r) := by
  have normal := IsaWitness.Cycle.Export.S3CallSub.callSub.memAtomic hw a64 back hi args
  obtain ⟨n, rfl, cfg, scope, atc, mem, so, le, sz, chunks, _⟩ := args
  have data : (ad.acctype == .AccessType_IFETCH) = false := by rw [atc.gpr]; rfl
  have result := Facts.memAtomic_step (Done := ReadTerminal r) cmp op scope atc mem so le sz chunks
    (fun before hr _ _ => alignmentAbort_taken_with_terminal ad va scope.plain.2.2.2.1
      (read_terminal hi.1.1 data before hr))
    (fun before _ fault _ hr _ _ shape access =>
      read_terminal hi.1.1 (by rw [access]; exact data) before hr
        va fault before shape rfl rfl)
  rcases result with ⟨old, final, ok, regs, _⟩ | ⟨final, trap, term⟩
  · rw [ok] at normal ⊢
    exact normal
  exact runOK2_of_taken_nonSvc trap (readTerminal_nonSvc term)

theorem atomic_nonSvcCalls {W : Footprint} (ctx : GapCtx fullInventory W x)
    (hw : WriteFpOK W) : NonSvcCalls W [.atomic] x := by
  intro α a u hk hi hq
  cases a with
  | mem mop =>
    cases mop with
    | atomic va cmp op ad =>
      obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
      have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
      obtain ⟨_, back, a64, _⟩ := facts.reachExec_execInv H reach
      have args := facts.memAtomicArgs_of_gapCtx va cmp op ad H reach H.noMteStoreOnly
        back hi hq.scope
      have key := atomic_nonSvc hw a64 back hi args
      exact ⟨fun _ => key, fun _ => runOK2_execInvW_to_execW key⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
