/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
public import IsaWitness.Chip.GB10.Ld1bBiAbortTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveMemoryFinishError
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishLevel
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.Ld1bWalkLevel
import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
import all IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
public import IsaWitness.Chip.GB10.SveInvalidSaved
public import IsaWitness.Chip.GB10.Ld1bBiFinishSaved

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve



theorem gb10_ld1bBi_taken_saved {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  let entry := {s with regs := Register.SEE.set ld1bBi.seeIndex s.regs}
  have hit := (sve_selected_word q ld1bBi (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word hit.2
  rw [← eq] at ran
  rcases sve_memory_finish_error ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran with
    gateOnly | ⟨_,u,hr,hm,ph,bad⟩
  · have enc : ThisInstrA64 entry.regs := thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
    exact sve_invalid_saved false (featureAt entry.regs .FEAT_BTI) entry (v2_see_config ready _)
      (cycleExecReady_see s ld1bBi.seeIndex phase) enc matched gateOnly
  · exact Ld1bRegistry.finish_saved x s latch matched ram mem inv u hr hm ph z bad

end IsaWitness.Chip.GB10
end
