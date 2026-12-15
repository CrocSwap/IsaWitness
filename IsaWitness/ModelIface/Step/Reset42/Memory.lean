/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Reset42.F700

public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.UserView.SeeScope
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable [IsaWitness.ModelIface.Step.StepFacts]
open Sail.ConcurrencyInterfaceV1

private theorem readByte42 (a : Nat) : SeeKeep (PreSail.readByte a : SailM _) := by
  rw [SeeKeep.iff]
  unfold WKeep
  intro v s
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, W]
  cases s.mem.get? a <;> rfl

private theorem readBytes42 (n a : Nat) : SeeKeep (PreSail.readBytes n a : SailM _) := by
  induction n generalizing a with
  | zero => exact SeeKeep.closed.pure _
  | succ n ih =>
    cases n with
    | zero => exact SeeKeep.closed.bind _ _ (readByte42 a) (fun _ => SeeKeep.closed.pure _)
    | succ n =>
      unfold PreSail.readBytes
      exact SeeKeep.closed.bind _ _ (readByte42 a) (fun _ =>
        SeeKeep.closed.bind _ _ (ih (a + 1)) (fun r => by cases r; exact SeeKeep.closed.pure _))

theorem SeeAuto.ArmFull.ConcurrencyInterfaceV1.sail_mem_read
    {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    SeeKeep (PreSail.sail_mem_read req : SailM _) := by
  unfold PreSail.sail_mem_read
  refine SeeKeep.closed.bind _ _ (SeeKeep.closed.logEvent _) (fun _ => ?_)
  exact SeeKeep.closed.bind _ _ (readBytes42 n req.pa.toNat) (fun _ => SeeKeep.closed.pure _)

end IsaWitness.Std.UserView.SeeScope
