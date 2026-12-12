/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DcMappedSat
public import IsaWitness.Std.Cycle.Proof.DcVa.DcMappedCache

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.DcMappedSat
set_option autoImplicit false

/-- One reachable strong call state exercises both contract arms. Every cache
record and size gives an actual nonfaulting result at physical address 0x20000. -/
public theorem dc_ic_mapped :
    ∃ (W : Footprint) (sX : State), GapCtx W sX ∧ ExecInvW W sX sX ∧
      ∀ (cr : CacheRecord) (size : Int),
        (∃ ad u, (CreateAccDescDC cr >>= fun a => AArch64_TranslateAddress 0#64 a true size) sX =
          .ok ad u ∧ IsFault ad = false ∧ ad.paddress.address.toNat = 0x20000) ∧
        (∃ ad u, (CreateAccDescIC cr >>= fun a => AArch64_TranslateAddress 0#64 a true size) sX =
          .ok ad u ∧ IsFault ad = false ∧ ad.paddress.address.toNat = 0x20000) := by
  obtain ⟨W,sX,c,hC,hs,hc,hm⟩ := mapped_reach
  exact ⟨W,sX,hC,hs,fun cr size =>
    ⟨DcVa.dcMapped_cache hC hs hc (hm false) cr size .AccessType_DC (.inl rfl),
     DcVa.dcMapped_cache hC hs hc (hm false) cr size .AccessType_IC (.inr rfl)⟩⟩

end IsaWitness.Chip.GB10.DcMappedSat
