/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloStageOneCycle
import all IsaWitness.Std.Forms.Sve.Whilelo.Body

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The low four instruction bits select the only predicate register
that WHILELO can change on a user return. -/
public theorem gb10_whilelo_other_p {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1b98,0x25221fe0#32),(0xa1b9c,0x25221cc1#32),
       (0xa1c98,0x25221fe0#32),(0xa1c9c,0x25221cc1#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) (i : Fin 16) (other : i.val ≠ (w.extractLsb' 0 4).toNat) :
    final.regs._P[i] = s.regs._P[i] := by
  let rn := w.extractLsb' 5 5
  let pd := w.extractLsb' 0 4
  obtain ⟨_,_,_,⟨v,write⟩,_⟩ := gb10_whilelo_stage_one_cycle (base := base) rn pd H matched aligned view
    (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
      rcases site with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
      · exact .inl ⟨.inl a,rfl,rfl,rfl⟩
      · exact .inr ⟨.inl a,rfl,rfl,rfl⟩
      · exact .inl ⟨.inr a,rfl,rfl,rfl⟩
      · exact .inr ⟨.inr a,rfl,rfl,rfl⟩) ok user
  rw [write]
  simp only [Forms.Sve.Whilelo.destination,pd,Fin.val_mk]
  apply Vector.getElem_set_ne <;> first | exact other | exact Ne.symm other | exact i.isLt | exact pd.isLt

end IsaWitness.Chip.GB10
