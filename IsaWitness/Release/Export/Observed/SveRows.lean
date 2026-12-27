/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Sve
public import IsaWitness.Chip.Interface.SveV1.LV2
public import IsaWitness.Release.Export.SveV1.JoinBI
public import IsaWitness.Release.Export.SveV1.L.Cycle
open IsaWitness.Std.SveV1 (LoadEffectsBI loadCycleBI loadFactsBI)
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Leak
open IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Release.Observed.Sve
set_option autoImplicit false
public section
variable {s t : State} {w : BitVec 32} {real : Type} [SailReal real]

theorem sailEntry (h : LoadFacts.entryZ s t) (w : BitVec 32) : entryZ s t w := .inl h

theorem sailImmediate : LoadFactsBI dataVATraceV3 := loadFactsBI

theorem fromV2 {tr : VATrace} (h : LoadFactsV2 tr) (imm : Bool) : failed imm := by
  intro real inst s t w start run ne
  exact sailEntry (h.failed real imm start run ne) w

theorem effectBound (h : LoadEffectsBI s t w) : effects dataVATraceV3 s t w := by
  rcases h with ok|⟨trace,ne,z⟩
  · exact .inl ok
  · exact .inr ⟨trace,ne,sailEntry z w⟩

theorem cycleBI (start : TransferStart (loadKey true) s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    effects dataVATraceV3 s t w ∧ (t.regs.PSTATE.EL = EL0 → cycleA64Word s = some w) := by
  have h := loadCycleBI start run
  exact ⟨effectBound h.1,h.2⟩

theorem noData (h : entryZ s t w) (missing : ¬ dataEntry s t w) : LoadFacts.entryZ s t :=
  h.elim id fun b => (missing b.1).elim

end
end IsaWitness.Release.Observed.Sve
