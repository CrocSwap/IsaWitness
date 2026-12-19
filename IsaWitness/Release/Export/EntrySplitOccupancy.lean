/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserEntryMemQuiet
public import IsaWitness.Release.Export.UserPacFailProjection
public import IsaWitness.Release.Export.UserSplitFault
public import IsaWitness.Release.Export.UserSplitLow
import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface
open IsaWitness.Release.Instruction.Lanes.Split
open IsaWitness.Release.Instruction.Lanes.Split.Base
open IsaWitness.Release.Instruction.Atomic.Synthetic (st entry)
namespace IsaWitness.Release.Export.EntrySplitOccupancy
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- The only premise of the split readiness claim is the architecture supplier. -/
theorem readyFacts : ModelFacts.ForArch := inferInstance

/-- The load facts are indexed by the same model supplier. -/
theorem lowFacts :
    ∃ h : ModelFacts.ForArch, @Arch.ArchFacts.Memory.Internal.LoadRead2.Facts h :=
  ⟨readyFacts, inferInstance⟩

/-- The translation list on the cleared page has an actual alternative. -/
theorem clearedAlt :
    ∃ a, a ∈ (translate cHigh (memOf initial) (accessOf simd true) 0x1000#64).alts := by
  rw [initial_mem]
  have h : (translate cHigh (fun i => (peekByte i).getD 0)
      (accessOf simd true) 0x1000#64).alts ≠ [] := by decide +kernel
  generalize (translate cHigh (fun i => (peekByte i).getD 0)
    (accessOf simd true) 0x1000#64).alts = xs at *
  cases xs with
  | nil => exact (h rfl).elim
  | cons a _ => exact ⟨a, List.mem_cons_self⟩

/-- The PAC failure projection starts at an execution boundary with matching registers. -/
theorem pacInput :
    Arch.UserEntryVlow.Facts ∧ Arch.UserEntryFlags.Facts ∧ Step.StepFacts ∧
      ∃ sX s : State, ExecW sX s ∧ projRegs s = projRegs sX :=
  ⟨inferInstance, inferInstance, SveV1.stepSupplier, st, st, entry, rfl⟩

/-- Use the actual exception handoff and take from a PAC failure on the synthetic state. -/
theorem takeInput :
    ModelFacts.ForArch ∧
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
        (s handoff t : State), Drive.Same s handoff ∧ Iesb.EntryCtx el handoff ∧
          CatchQuiet handoff ∧ ∃ e : exception,
            AArch64_TakeException el rec ret off handoff = .error (.User e) t := by
  letI : Step.StepFacts := SveV1.stepSupplier
  have frame := entry.2.1
  obtain ⟨el,rec,handoff,t,_,same,ctx,quiet,take,_⟩ :=
    Step.S3Undef.pacFail_take st entry.1 frame.1.1 frame.1.2.1 frame.2 0#2
  exact ⟨readyFacts,el,rec,st.regs._PC,0,st,handoff,t,same,ctx,quiet,_,take⟩

end IsaWitness.Release.Export.EntrySplitOccupancy
