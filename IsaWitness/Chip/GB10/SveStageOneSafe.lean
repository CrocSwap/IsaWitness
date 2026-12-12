/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTopSafe
public import IsaWitness.Chip.GB10.SveReachFetch
public import IsaWitness.Chip.GB10.SveFetchQuery
public import IsaWitness.Chip.GB10.SveFetchSuccess
public import IsaWitness.Chip.GB10.SveLibcSelect
public import IsaWitness.Chip.GB10.SveTopBtt

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Translate

/-- The stage 1 libc inventory fixes the key at the relocated PC. Fetch
and handler reachability follow from the instruction view and cycle inputs. -/
theorem gb10_sve_stage_one_safe {real : Type} [SailReal real]
    {base : Nat} {k : Key model}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} {s0 s1 : State} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (hdraws : cycleDraws s = .ok req s0)
    (hpend : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (mem : Mem.Store.MemPremises s) (matched : MatchesChipFull gb10 s.regs)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    (∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
    KeepsBtt (__TopLevel (real := real) ()) s := by
  obtain ⟨s4,drawn,rf⟩ := sve_reach_fetch H hdraws hpend
  obtain ⟨sF,sX,reach⟩ := sve_fetch_success H rf aligned view
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  obtain ⟨⟨key,hk,result⟩,good,clean⟩ := gb10_sve_top_safe (real := real) H reach mem q eq matched
  have same := Option.some.inj (hk.symm.trans sel)
  exact ⟨⟨drawn,sF,sX,reach,same ▸ result⟩,good,clean,
    gb10_sve_top_btt (real := real) H reach mem q eq matched⟩

end IsaWitness.Chip.GB10
end
