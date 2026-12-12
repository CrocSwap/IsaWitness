/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbStageOneCycle
public import IsaWitness.Chip.GB10.WhileloStageOneCycle
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Std.Translate
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

/-- On a user return at any of the six register-only sites, the translated
fetch accounts for the entire memory change, even if it updated a descriptor. -/
public theorem gb10_sve_stage_one_read_only {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1b8c,0x0420e3e6#32),(0xa1b98,0x25221fe0#32),(0xa1b9c,0x25221cc1#32),
       (0xa1c8c,0x0420e3e6#32),(0xa1c98,0x25221fe0#32),(0xa1c9c,0x25221cc1#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      final.mem = applyUpdate c.ee s.mem u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
  rcases site with ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩
  · exact (gb10_cntb_stage_one_cycle (base := base) H matched aligned view (.inl pc) ok user).2.2.2.2
  · exact (gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inl pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.2
  · exact (gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inl pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.2
  · exact (gb10_cntb_stage_one_cycle (base := base) H matched aligned view (.inr pc) ok user).2.2.2.2
  · exact (gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inr pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.2
  · exact (gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inr pc,rfl,rfl,rfl⟩) ok user).2.2.2.2.2.2

end IsaWitness.Chip.GB10
