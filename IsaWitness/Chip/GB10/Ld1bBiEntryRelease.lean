/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiWalkRelease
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

theorem gb10_ld1bBi_entry_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (sel : (decoder Empty).select q = some ld1bBiKey) (eq : encode x = q.word)
    (ready : Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    (⟨ld1bBiKey,ld1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  refine gb10_ld1bBi_walk_release q x s sel eq ready phase latch matched ?_
  unfold Ld1bRegistry.ActiveWalk
  intro vl n m active safe u init data seed hr hm he hp
  exact sve_walk_frame ram mem inv hr hm hp

end IsaWitness.Chip.GB10
end
