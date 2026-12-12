/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveWordExample
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem ram {u : BitVec 32} : Cycle.DataMemoryBacked (st u) := by
  refine Cycle.dataMemoryBacked_of_chain (st u) tbM tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) ?_ ?_
  · intro va
    rcases cfg_half (u := u) va with h | h <;> rw [h]
    · exact isSome_of_any (chain_lo (u := u))
    · exact isSome_of_any (chain_hi (u := u))
  · intro va c hc
    right
    rcases cfg_half (u := u) va with h | h <;> rw [h] at hc
    · have := (chain_lo (u := u)); rw [hc] at this; exact layout_of_ok c this
    · have := (chain_hi (u := u)); rw [hc] at this; exact layout_of_ok c this
  · intro l hl; simp only [tbM]; omega
  · intro l hl i hi; apply backed; simp only [tbM]; omega
  · intro i hi; apply backed; omega
  · intro l hl; simp only [tbM]; omega
  · intro k
    have inv := Ld1bRegistry.inv_setup (u := st u) 1 0 (-1) (some 123) rfl []
    have h := bigEndian_run_noNV2 k (st u) rfl rfl CntbRegistry.ready.aa64el0
      CntbRegistry.ready.noAArch32Above inv.1.1.2.1.1.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 (st u).regs) = some false
    exact congrArg some (by decide +kernel : LdstKit.BigEnd.bigEnd0 CntbRegistry.start.regs = false)

end IsaWitness.Chip.GB10.SveWordExample
