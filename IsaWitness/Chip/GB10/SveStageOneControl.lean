/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchBytes
public import IsaWitness.Chip.GB10.SveStageOneELR
public import IsaWitness.Chip.GB10.SveStageOneFaultFlags
public import IsaWitness.Chip.GB10.SveStageOneEndFlags
public import IsaWitness.Chip.GB10.SveStageOneWrites
public import IsaWitness.Chip.GB10.SveStageOneNext
public import IsaWitness.Chip.GB10.SveChangedFlags
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- A readable roster instruction has a final state. A user return
advances PC and restricts changes to the encoded destination. An
exception saves the original PC and preserves all four condition flags. -/
theorem gb10_sve_stage_one_control {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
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
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      let flags := final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V
      (final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
        (¬ flags → k = whileloKey) ∧
        (∀ i : Fin 31, final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] → k = cntbKey ∧ i.val = 6) ∧
        (∀ i : Fin 16, final.regs._P[i] ≠ s.regs._P[i] →
          k = whileloKey ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
        (∀ i : Fin 32, final.regs._Z[i] ≠ s.regs._Z[i] →
          k = ld1bBiKey ∧ i.val = (w.extractLsb' 0 5).toNat)) ∨
      (final.regs.PSTATE.EL ≠ EL0 ∧ flags ∧
        final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC) := by
  obtain ⟨final,ok,_⟩ := gb10_sve_stage_one_cycle (real := real) H matched aligned view h
  refine ⟨final,ok,?_⟩
  by_cases user : final.regs.PSTATE.EL = EL0
  · exact .inl ⟨user,(gb10_sve_stage_one_frame H matched aligned view h ok user).1,
      gb10_sve_stage_one_next H matched aligned view h ok user,
      fun changed => (gb10_sve_changed_flags H matched aligned view h ok user changed).1,
      gb10_sve_stage_one_writes H matched aligned view h ok user⟩
  refine .inr ⟨user,?_,gb10_sve_stage_one_elr H matched aligned view h ok user⟩
  cases obs : cycleA64Word s with
  | none =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,receipt,_⟩ := gb10_sve_stage_one_preempt H matched aligned view ok obs
    obtain ⟨_,_,_,_,_,ps,_⟩ := receipt
    rw [ps]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | some x =>
    obtain ⟨_,_,_,reach⟩ := sve_observed_reach H obs
    have same := (fetch_physical H reach).1
    rw [view] at same
    cases same
    obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
    obtain ⟨d,f,u,z,r,flags,paths⟩ := gb10_sve_stage_one_fault_flags H matched aligned view h ok obs user
    refine gb10_sve_stage_one_end_flags (real := real) (detail := fun _ _ => True)
      H q eq matched ⟨d,f,u,z,r,flags,?_⟩
    rcases paths with undef | ⟨dec,done,_⟩
    · exact .inl undef
    · exact .inr ⟨dec,done,trivial⟩

end IsaWitness.Chip.GB10
end
