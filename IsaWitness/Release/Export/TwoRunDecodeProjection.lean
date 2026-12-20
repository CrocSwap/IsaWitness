/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

public noncomputable section
namespace IsaWitness.Release.Export.FaultProjection
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SveV1 IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.TwoRunMachineTop
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

variable {real : Type} [SailReal real] {s f m t : State}
  {d : __InstrEnc × BitVec 32} {w : BitVec 32}

/-- On a covered decoder path, a successful instruction with a ready
post-state cannot fail in the retirement event or the epilogue. A taken
exception reaches exactly the post-handler state of the replay. -/
theorem decodeExecFault_projection {P : State → Prop}
    (reach : ReachExec s f m d w) (running : Halted () m = .ok false m)
    (replay :
      (∃ z, (__DecodeA64 (real := real) m.regs._PC.toNat w : SailM Unit) m = .ok () z ∧
        CycleExecReady z) ∨
      (∃ z y, (__DecodeA64 (real := real) m.regs._PC.toNat w : SailM Unit) m =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () y ∧ P y))
    (fault : DecodeExecFault real s t) : P t := by
  obtain ⟨a,⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩,fetch,mid⟩ := reach
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,draw',poll',reset',pre',addr',fetch',mid',bad⟩ := fault
  rw [draw] at draw'; cases draw'
  rw [poll] at poll'; cases poll'
  rw [reset] at reset'; cases reset'
  rw [pre] at pre'; cases pre'
  rw [addr] at addr'; cases addr'
  rw [fetch] at fetch'; cases fetch'
  rw [mid] at mid'; cases mid'
  rcases replay with ⟨z,dec,ready⟩ | ⟨z,y,dec,done,post⟩
  · have run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) m = .ok () z := by
      rw [decodeExecute_eq w m running (fun _ _ h => by rw [dec] at h; cases h), dec]
    obtain ⟨u,v,event,done,_⟩ := finishRetired ready
    change PMUEvent PMU_EVENT_INST_RETIRED z = .ok () u at event
    rcases bad with ⟨_,_,err,_⟩ | ⟨_,_,_,_,ok,ev,err,_⟩
    · simp only [bind, EStateM.bind, run, event] at err
      cases err
    · rw [run] at ok; cases ok
      rw [event] at ev; cases ev
      rw [done] at err; cases err
  · have run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) m =
        .error (.User (.Error_ExceptionTaken ())) z := by
      rw [decodeExecute_eq w m running (fun e _ h => by
        rw [dec] at h; injection h with he; injection he with he; subst he; rfl), dec]
    rcases bad with ⟨_,_,err,rest⟩ | ⟨_,_,_,_,ok,_⟩
    · simp only [bind, EStateM.bind, run, EStateM.Result.error.injEq, Error.User.injEq] at err
      obtain ⟨rfl,rfl⟩ := err
      have handled := execHandler_taken d z
      rcases rest with ⟨_,ok,fin⟩ | ⟨_,_,fail,_⟩
      · rw [handled] at ok; cases ok
        rw [done] at fin; cases fin
        exact post
      · simp only [bind, EStateM.bind, handled, done] at fail
        cases fail
    · rw [run] at ok; cases ok

/-- Pure success case for instruction suppliers. -/
theorem no_decodeExecFault {z : State}
    (reach : ReachExec s f m d w) (running : Halted () m = .ok false m)
    (dec : (__DecodeA64 (real := real) m.regs._PC.toNat w : SailM Unit) m = .ok () z)
    (ready : CycleExecReady z) : ¬ DecodeExecFault real s t :=
  fun fault => decodeExecFault_projection (P := fun _ => False) reach running
    (.inl ⟨z,dec,ready⟩) fault

end IsaWitness.Release.Export.FaultProjection
end
