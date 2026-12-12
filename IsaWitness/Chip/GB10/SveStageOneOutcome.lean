/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSafe
public import IsaWitness.Chip.GB10.SveRetireOrTaken
public import IsaWitness.Chip.GB10.SveMemoryDecodeError
public import IsaWitness.Chip.GB10.SveRegisterError
public import IsaWitness.Chip.GB10.SveTopRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
private theorem fetch_error {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z)
    (nt : IsExceptionTaken ex ≠ true) : ex = .Error_Undefined () := by
  subst w
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨p,inList,active⟩ := q.admitted
  have bounds : 0 ≤ p.descriptor.seeIndex ∧ p.descriptor.seeFloor = none := by
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ready := sve_fetch_ready p.descriptor bounds.1 bounds.2 H reach
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  change p ∈ ([⟨whileloKey,whilelo⟩, ⟨cntbKey,cntb⟩, ⟨dupKey,dup⟩, ⟨ptrueKey,ptrue⟩] ++
    [⟨ld1bBrKey,ld1bBr⟩, ⟨ld1bBiKey,ld1bBi⟩, ⟨st1bBrKey,st1bBr⟩, ⟨st1bBiKey,st1bBi⟩] :
      List (Pattern model)) at inList
  rcases List.mem_append.mp inList with reg | data
  · exact gb10_sve_register_error q sX ⟨p,reg,active,ready⟩ phase latch mt inv ex z ran nt
  · exact gb10_sve_memory_decode_error q sX ⟨p,data,active,ready⟩ phase latch mt ram access inv ex z ran nt

/-- Every reached SVE instruction in the GB10 inventory finishes the cycle
through retirement, a taken exception, or undefined instruction entry. -/
theorem gb10_sve_top_outcome {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final := by
  obtain ⟨_,out,clean,_⟩ := gb10_sve_fetch_release (real := real) H reach mem q eq matched
  apply sve_retire_or_taken reach H.ready.cfg.debugOff out clean
  intro ex z ran nt
  have err := fetch_error H reach mem q eq matched ex z ran nt
  refine ⟨err,gb10_sve_fetch_handler H reach mem q eq matched ex z ran ?_⟩
  rw [err]
  rfl

open IsaWitness.Std.Translate

/-- Stage 1 site safety with an explicit final state for the same fetched word. -/
theorem gb10_sve_stage_one_outcome {real : Type} [SailReal real]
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
    (∃ drawn sF sX final, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final) ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
    KeepsBtt (__TopLevel (real := real) ()) s := by
  obtain ⟨⟨drawn,sF,sX,reach,result⟩,safe⟩ :=
    gb10_sve_stage_one_safe (real := real) H hdraws hpend aligned view mem matched h
  obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
  obtain ⟨final,ok,outcome⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
  exact ⟨⟨drawn,sF,sX,final,reach,result,ok,outcome⟩,safe⟩

end IsaWitness.Chip.GB10
end
