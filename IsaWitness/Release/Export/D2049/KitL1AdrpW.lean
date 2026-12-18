/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitL1Adrp
/-!
# IsaWitness.Release.Export.D2049.KitL1AdrpW

D2049 joint witnesses for `KitL1Adrp`: each theorem's hypotheses hold together at a concrete
point (an EL0 state; a 4 KiB-aligned base and an offset; a user view whose `pc` is their sum).
-/
@[expose] public section
namespace IsaWitness.Release.Export.D2049.KitL1AdrpW
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
set_option autoImplicit false

theorem w_addrRel_hWf_keep : ∃ (_ : Bool) (_ : Forms.AddressRelative.Operands)
    (m : IsaWitness.Std.State), m.regs.PSTATE.EL = 0#2 :=
  ⟨true, ⟨8#5, 0#19, 0#2⟩, default, rfl⟩

theorem w_pageOf_add : ∃ (base _ : BitVec 64), base.toNat % 4096 = 0 :=
  ⟨0x1000#64, 0x2f17c8#64, by decide⟩

theorem w_adrpU_page : ∃ (_ : Forms.AddressRelative.Operands) (u : UserRegs) (base off : BitVec 64),
    u.pc = base + off ∧ base.toNat % 4096 = 0 :=
  ⟨⟨8#5, 0x60#19, 2#2⟩, { projRegs default with pc := 0x1000#64 + 0x2f17c8#64 }, 0x1000#64,
    0x2f17c8#64, rfl, by decide⟩

end IsaWitness.Release.Export.D2049.KitL1AdrpW
