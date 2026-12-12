/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 18000

/-- All four memory forms share these entry premises on the writable
mapping with arbitrary P0 low bits, X0 and Z0. -/
public theorem sve_entry_family (m : BitVec 16) (b : BitVec 64) (z : BitVec 2048) :
    let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b (-1) (some z) CntbRegistry.start.regs}
    CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ ExecInvW [] s s := by
  intro s
  have inv := Ld1bRegistry.inv_setup (u := s) m b (-1) (some z) rfl []
  exact ⟨inv.1.1.1,thisInstrA64_iff.2 rfl,(vheWitnessMatches (-1)).full,
    Ld1bRegistry.ram_setup m b (-1) (some z) rfl rfl,
    Ld1bRegistry.mem_setup m b (-1) (some z) rfl,inv⟩

end IsaWitness.Chip.GB10
