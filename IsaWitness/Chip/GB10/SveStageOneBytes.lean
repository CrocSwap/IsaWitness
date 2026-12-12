/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSafe
public import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.Arch.Fetch.V22
import all IsaWitness.Std.Arch.Fetch.FetchControl
import all IsaWitness.Std.Cycle.Defs.Defs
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

/-- Four physical bytes after the translation update give the stage-one word.
The fetch hypothesis supplies the configuration, RAM guards and memory premises. -/
theorem gb10_sve_stage_one_bytes {real : Type} [SailReal real]
    {base : Nat} {k : Key model}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} {s0 s1 : State} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (hdraws : cycleDraws s = .ok req s0)
    (hpend : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    (matched : MatchesChipFull gb10 s.regs)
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

  obtain ⟨attrs,g,p,alts⟩ := okResult_singleton _ _ _ translated
  obtain ⟨a,_,_,ha,_,fa,_,_⟩ := ifetchAcc_run H.hacc
  subst a
  rw [← fa] at alts
  have hm : (⟨.ok pa attrs g p,u⟩ : Alt) ∈
      (translate c (memOf s) (accessOf acc true) s.regs._PC).alts := by rw [alts]; simp
  cases H.tr with
  | fault k lvl _ _ allFault =>
    have bad := allFault _ hm
    cases bad
  | mapped scope mem allOk =>
    obtain ⟨_,_,_,_,success,nd,_⟩ := allOk _ hm
    cases success
    have lane (i : Nat) (hi : i < 4) :
        el0FetchByte? s (s.regs._PC + BitVec.ofNat 64 i) =
          (applyUpdate c.ee s.mem u).get? (pa + i) := by
      obtain ⟨cfg, address⟩ := fetchWord_translateLane s _ c scope.cfg aligned pa u translated i hi
      simp [el0FetchByte?,cfg,address,need,nd i hi]
    have view : fetchWord? s s.regs._PC = some w := by
      have e0 : el0FetchByte? s s.regs._PC = some b0 := by simpa using (lane 0 (by decide)).trans h0
      have e1 : el0FetchByte? s (s.regs._PC + 1) = some b1 := (lane 1 (by decide)).trans h1
      have e2 : el0FetchByte? s (s.regs._PC + 2) = some b2 := (lane 2 (by decide)).trans h2
      have e3 : el0FetchByte? s (s.regs._PC + 3) = some b3 := (lane 3 (by decide)).trans h3
      unfold fetchWord?
      rw [e0,e1,e2,e3,word]
      rfl
    exact gb10_sve_stage_one_safe H hdraws hpend aligned view mem matched h

end IsaWitness.Chip.GB10
end
