/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryLoadTerminalDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryAlignmentFaultDefs
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryAlignmentFault
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryStoreTerminal
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchData

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime
open IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

theorem alignmentAbort_taken_with_terminal {terminal : State → Prop} {s : State} (acc :
  AccessDescriptor) (va : BitVec 64) (noLs64 : acc.ls64 = false)
    (entry : DataAbortEntryWith terminal s acc) :
    ∃ final, (AlignmentFault acc >>= AArch64_Abort va) s = .error (.User (.Error_ExceptionTaken ()))
      final ∧ terminal final := by
  obtain ⟨fault, before, record, shape, access, frame⟩ := alignmentFault_record acc s noLs64
  obtain ⟨final, taken, ended⟩ := entry va fault before shape access frame.1
  exact ⟨final, (bind_okS record).trans taken, ended⟩

private theorem memRead2_alignmentFault_taken_with_terminal {terminal : State → Prop} {s : State}
  {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} (pair highFirst : Bool)
    (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    ∃ final, Mem_read__2 va n acc pair highFirst s = .error (.User (.Error_ExceptionTaken ())) final
      ∧ terminal final := by
  let Taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
  change Taken (Mem_read__2 va n acc pair highFirst s)
  unfold Mem_read__2
  dsimp only
  refine StepFetch.result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine StepFetch.result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready :=  first.trans second
  refine StepFetch.result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  obtain ⟨final, taken, ended⟩ := alignmentAbort_taken_with_terminal acc va noLs64 (entry cut
    (ready.trans cutFrame).1)
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩

theorem memRead_alignmentFault_taken_with_terminal {terminal : State → Prop} {s : State} {va :
  BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (guard : alignmentAbortGuard s va n acc false)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
      := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨t, taken, ended⟩ := memRead2_alignmentFault_taken_with_terminal false false guard noLs64
    entry
  exact ⟨t, by simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, taken], ended⟩

end IsaWitness.Std.Translate.Proof
