/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.CntbPatternValue
public import IsaWitness.Chip.GB10.CntbDecodeMemory
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Cntb SimdLength
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

/-- A selected CNTB returning to EL0 writes the count unless Rd denotes XZR. -/
theorem gb10_cntb_pattern_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& cntb.mask = cntb.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧
    (∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
      final.mem = applyUpdate c.ee s.mem update) ∧
    ∃ x : Fields, encode x = w ∧
      final.regs.gpr = (Forms.AddSubShift.writeX64 x.rd
        (countValue x.imm4 x.pattern s.regs) s.regs).gpr := by
  let p : Pattern model := ⟨cntbKey,cntb⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨obs,drawn,sF,sX,reach,_,t,_,dec,_,_,_,gpr,pred,vec,mt,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨⟨pa,update,tr,hm⟩,g,hp0,hz⟩ := sve_stage_one_entry H reach aligned view
  have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
  have matchedX := sve_fetch_match H reach matched
  rw [← eq] at dec
  obtain ⟨x,word,regs,_,_⟩ :=
    gb10_cntb_pattern_value q sX sel ready phase inv.1.1.2.1.2 matchedX inv t dec
  have memory := gb10_cntb_decode_memory q sX sel ready phase inv.1.1.2.1.2 matchedX inv t dec
  unfold countValue at regs
  rw [SveFetchExample.length_frame H reach] at regs
  refine ⟨obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,?_,?_,
    ⟨pa,update,tr,mt.trans (memory.trans hm)⟩,x,word.trans eq,?_⟩
  · rw [pred,regs]
    unfold Forms.AddSubShift.writeX64
    split <;> exact hp0
  · rw [vec,regs]
    unfold Forms.AddSubShift.writeX64
    split <;> exact hz
  · rw [gpr,regs]
    unfold countValue Forms.AddSubShift.writeX64
    split
    · exact g
    · exact congrArg (fun a => a.setIfInBounds x.rd.toNat (countValue x.imm4 x.pattern s.regs)) g

end IsaWitness.Chip.GB10
end
