/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SveMappedNext
public import IsaWitness.Chip.GB10.SveFlagsFrame
import IsaWitness.Chip.GB10.CntbDecodeFlags
import IsaWitness.Chip.GB10.DupDecodeFlags
import IsaWitness.Chip.GB10.PtrueDecodeFlags
import IsaWitness.Chip.GB10.Ld1bBrDecodeFlags
import IsaWitness.Chip.GB10.Ld1bBiDecodeFlags
import IsaWitness.Chip.GB10.St1bBrDecodeFlags
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000

/-- Among the eight supported SVE patterns, a change to NZCV during
a cycle returning to EL0 identifies the WHILELO pattern. -/
theorem gb10_sve_pattern_flags {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    p.key = whileloKey ∨
      (final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
       final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V) := by
  by_cases wh : p.key = whileloKey
  · exact .inl wh
  right
  obtain ⟨_,_,_,sX,reach,_,t,u,hDec,hPmu,hEnd⟩ :=
    gb10_sve_word_retires H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have live := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [hDec, cycleOutcomeReady_ok_iff] at live
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  obtain ⟨n,z,c',v⟩ := sve_fetch_flags H reach
  obtain ⟨fn,fz,fc,fv⟩ := sve_retired_flags live hPmu hEnd
  have frame : t.regs.PSTATE.N = sX.regs.PSTATE.N ∧ t.regs.PSTATE.Z = sX.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = sX.regs.PSTATE.C ∧ t.regs.PSTATE.V = sX.regs.PSTATE.V := by
    rw [← eq] at hDec
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (wh rfl)
    · have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
      exact gb10_cntb_decode_flags q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
      exact gb10_dup_decode_flags q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
      exact gb10_ptrue_decode_flags q sX sel ready phase latch mt inv t hDec
    · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
      exact gb10_ld1bBr_decode_flags q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
      exact gb10_ld1bBi_decode_flags q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
      exact gb10_st1bBr_decode_flags q sX sel ready phase latch mt ram access inv t hDec
    · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
      rw [gb10_st1bBi_stage_one_frame q sX sel ready phase latch mt ram access inv t hDec]
      exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,d,e⟩ := frame
  exact ⟨fn.trans (a.trans n),fz.trans (b.trans z),fc.trans (d.trans c'),fv.trans (e.trans v)⟩

end IsaWitness.Chip.GB10
end
