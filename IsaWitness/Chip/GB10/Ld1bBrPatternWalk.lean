/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveMemoryFinishOk
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.Ld1bBrFinishPatternWalk
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

theorem gb10_ld1bBr_pattern_walk {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ x : Fields, encode x = q.word ∧ (x.rm == 31#5) = false ∧
      Ld1bBrRegistry.PatternWalk x (lengthAt s.regs).toNat
        (Register.SEE.set ld1bBr.seeIndex s.regs) s z := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  obtain ⟨valid,u,hr,hm,live,ok⟩ := sve_memory_finish_ok ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram mem inv
    (fun _ _ r m p => Ld1bBrRegistry.finish_taken x _ ready.aarch64 latch matched ram mem inv r m p) z ran
  have walk := Ld1bBrRegistry.finish_pattern_walk x _ ready.aarch64 latch matched ram mem inv hr hm live z ok
  unfold Ld1bBrRegistry.PatternWalk at walk
  rw [hr,hm] at walk
  exact ⟨x,eq,valid,walk⟩

end IsaWitness.Chip.GB10
end
