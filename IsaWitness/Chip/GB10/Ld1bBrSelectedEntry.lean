/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrExactQuery
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBrInactiveRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof Leak.Sve
set_option maxRecDepth 16000

theorem gb10_ld1bBr_selected_entry {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ld1bBrKey)
    (ready : Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  have active := (sve_selected_word q ld1bBr (by simp [patterns]) sel ready).1
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  exact gb10_ld1bBr_entry_release q x s eq sel ready phase latch matched ram mem inv

end IsaWitness.Chip.GB10
