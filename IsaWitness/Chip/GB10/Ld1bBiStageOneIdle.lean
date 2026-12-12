/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.Ld1bBiIdleEffect
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
public import IsaWitness.Chip.GB10.Ld1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
public import IsaWitness.Chip.GB10.Ld1bBiEntryRelease
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode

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

theorem gb10_ld1bBi_stage_one_idle {real : Type} [SailReal real] (q : Query) (s : State)
    (_sel : (decoder Empty).select q = some ld1bBiKey)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (x : Fields) (eq : encode x = q.word)
    (mask : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.regs._Z[zt x].extractLsb' 0 (lengthAt s.regs).toNat = 0 ∧ z.mem = s.mem := by
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
  simp [ValidImplementedVectorLength] at valid
  have hv : (lengthAt s.regs).toNat ≤ 2048 := by omega
  have bytes : (lengthAt s.regs).toNat % 8 = 0 := by omega
  rw [← eq] at ran
  obtain ⟨_,u,ur,um,phaseU,ok⟩ := sve_memory_finish_ok ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ram mem inv
    (fun _ => Ld1bRegistry.finish_taken x s latch matched ram mem inv) z ran
  obtain ⟨zero,hm⟩ := Ld1bRegistry.idle_effect x _ hv bytes u phaseU
    (by rw [ur]; exact matched) (by rw [ur]; exact mask) z ok
  exact ⟨zero,hm.trans um⟩

end IsaWitness.Chip.GB10
end
