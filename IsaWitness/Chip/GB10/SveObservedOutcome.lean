/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneOutcome
public import IsaWitness.Chip.GB10.SveObservedReach
public import IsaWitness.Chip.GB10.SveFetchBytes
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode

/-- The source observer identifies the backed instruction bytes, registry
key at every admitted floor, and full cycle outcome at a stage 1 site. -/
theorem gb10_sve_observed_outcome {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (observed : cycleA64Word s = some w)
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
    fetchWord? s s.regs._PC = some w ∧
    (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      pa + 4 < 2 ^ 56 ∧ (∀ i < 4, isMMIO (pa + i) = false) ∧
      (∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) ∧
      w = readWordLE (applyUpdate c.ee s.mem u) pa) ∧
    (∀ q : Query, q.word = w → (decoder Empty).select q = some k) ∧
    (∃ drawn sF sX final, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final) ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
    KeepsBtt (__TopLevel (real := real) ()) s := by
  obtain ⟨drawn,sF,sX,reach⟩ := sve_observed_reach H observed
  obtain ⟨q,eq,_,selected,_⟩ := SveLibc.selected_at h
  obtain ⟨view,bytes,key,hit,stable,result⟩ := sve_fetch_bytes H reach q eq
  have same := Option.some.inj (hit.symm.trans selected)
  subst key
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨final,ok,outcome⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
  obtain ⟨_,good,clean⟩ := gb10_sve_top_safe (real := real) H reach mem q eq matched
  exact ⟨view,bytes,stable,⟨drawn,sF,sX,final,reach,result,ok,outcome⟩,good,clean,
    gb10_sve_top_btt H reach mem q eq matched⟩

end IsaWitness.Chip.GB10
end
