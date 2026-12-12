/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiWalkRelease
public import IsaWitness.Chip.GB10.SveWalkFrame

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

theorem gb10_st1bBi_entry_release {real : Type} [SailReal real] (q : Query) (x : Fields) (s : State)
    (eq : encode x = q.word) (sel : (decoder Empty).select q = some st1bBiKey)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  exact gb10_st1bBi_walk_release q x s eq sel ready phase latch matched fun _ _ _ hr hm hp =>
    sve_walk_frame ram mem inv hr hm hp

end IsaWitness.Chip.GB10
end
