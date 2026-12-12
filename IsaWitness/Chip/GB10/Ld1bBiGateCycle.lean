/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiAbortCycle
public import IsaWitness.Chip.GB10.SveMemoryAccessTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.SveObservedNone
public import IsaWitness.Chip.GB10.Ld1bBiAbortTrace
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.Ld1bBiStageOneFrame
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.SveAccess IsaWitness.Std.SimdLength
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

/-- An observed exceptional byte load handles Undefined or enters
through the branch-target guard, an access trap or a failing active lane.
The receipt belongs to the state passed to the cycle epilogue. -/
theorem gb10_ld1bBi_gate_cycle {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z, ReachExec s sF sX drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧
        let entry := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
        SveGateReceipt entry.regs z ∨
        ∃ (x : Fields) (u : State), encode x = w ∧ u.regs = entry.regs ∧ u.mem = sX.mem ∧
          CycleExecReady u ∧
          (finish x (lengthAt sX.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
          Ld1bRegistry.AbortTrace x (lengthAt sX.regs).toNat u z)) := by
  obtain ⟨drawn,sF,sX,z,reach,paths⟩ :=
    gb10_ld1bBi_abort_cycle H matched aligned view site ok obs above
  refine ⟨drawn,sF,sX,z,reach,?_⟩
  rcases paths with undef | ⟨bad,done,trap | abort⟩
  · exact .inl undef
  · have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
    have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    have mt := sve_fetch_match H reach matched
    let entry := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
    have enc : ThisInstrA64 entry.regs :=
      thisInstrA64_iff.2 (thisInstrA64_iff.1 inv.1.1.2.1.2)
    exact .inr ⟨bad,done,.inl (sve_memory_access_trace _ entry (v2_see_config ready _)
      (cycleExecReady_see sX ld1bBi.seeIndex phase) enc mt trap)⟩
  · exact .inr ⟨bad,done,.inr abort⟩

end IsaWitness.Chip.GB10
end
