/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveUndefinedRegs
public import IsaWitness.Chip.GB10.SveUndefinedTrace
public import IsaWitness.Chip.GB10.SveReachedPc
import all IsaWitness.Std.Cycle.OutcomeDefs

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open IsaWitness.Std.Exception

/-- The Undefined handler saves the pre-fetch PC at either target level. -/
theorem gb10_sve_undefined_return {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s sF sX z final : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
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
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    (final.regs.PSTATE.EL = EL1 ∨ final.regs.PSTATE.EL = EL2) ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = z.regs ∧
      rec.exceptype = .Exception_Uncategorized ∧
      Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec s.regs._PC 0 before final := by
  obtain ⟨see,regs⟩ := gb10_sve_undefined_regs H matched reach h bad
  have pc : z.regs._PC = s.regs._PC := by rw [regs]; exact (sve_reached_pc H reach).1
  obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨before,rec,same,_,kind,levels,_,receipt,level,saved⟩ :=
    gb10_sve_undefined_trace H reach mem q eq matched bad entry
  rw [level,← pc]
  exact ⟨levels,saved,before,rec,same,kind,receipt⟩

end IsaWitness.Chip.GB10
end
