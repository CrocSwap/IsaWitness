/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopSafe
public import IsaWitness.Chip.GB10.SveReachFetch
public import IsaWitness.Chip.GB10.SveFetchQuery
public import IsaWitness.Chip.GB10.SveFetchSuccess

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Translate

/-- A mask match on the initial instruction bytes fixes the selected inventory
entry and excludes both model errors and SError on the non-interrupting cycle. -/
theorem gb10_sve_word_safe {real : Type} [SailReal real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} {s0 s1 : State} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (hdraws : cycleDraws s = .ok req s0)
    (hpend : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (mem : Mem.Store.MemPremises s) (matched : MatchesChipFull gb10 s.regs)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) :
    (∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      ∃ e, lookup inventory p.key = some e ∧ WordResult e w sX) ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s := by
  obtain ⟨s4,drawn,rf⟩ := sve_reach_fetch H hdraws hpend
  obtain ⟨sF,sX,reach⟩ := sve_fetch_success H rf aligned view
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨⟨k,hk,result⟩,safe⟩ := gb10_sve_top_safe (real := real) H reach mem q eq matched
  have key := Option.some.inj (hk.symm.trans sel)
  exact ⟨⟨drawn,sF,sX,reach,key ▸ result⟩,safe⟩

end IsaWitness.Chip.GB10
end
