/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.PtruePatternValue
public import IsaWitness.Chip.GB10.PtrueDecodeMemory
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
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

open Forms.Sve Forms.Sve.Ptrue SimdLength
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

/-- Every selected PTRUE returning to EL0 writes exactly its generated predicate.
The only memory effect is the fetch translation update. -/
theorem gb10_ptrue_pattern_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& ptrue.mask = ptrue.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._Z = s.regs._Z ∧
    (∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
      final.mem = applyUpdate c.ee s.mem update) ∧
    ∃ (x : Fields) (u t : State), encode x = w ∧ u.regs._P = s.regs._P ∧
      PtrueValue (destination x) (lengthAt s.regs).toNat (width x) x.pattern u t ∧
      final.regs._P = t.regs._P ∧
      let vl := (lengthAt s.regs).toNat
      let lanes := Sail.Int.toNatChecked (Int.ediv vl (width x))
      let size := Sail.Int.toNatChecked (Int.ediv (width x) 8)
      let count := Cntb.elements (Int.ediv vl (width x)) x.pattern
      ∃ (init : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (zero : Bool),
        final.regs._P = s.regs._P.set (destination x)
          (Write.predicateValue s.regs._P[destination x] (Fill.fill lanes (pbit size count) init) zero) := by
  let p : Pattern model := ⟨ptrueKey,ptrue⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨obs,drawn,sF,sX,reach,_,t,_,dec,_,_,_,gpr,pred,vec,mt,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨⟨pa,update,tr,hm⟩,g,hp0,hz⟩ := sve_stage_one_entry H reach aligned view
  have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
  have matchedX := sve_fetch_match H reach matched
  rw [← eq] at dec
  obtain ⟨x,u,word,regs,_,value⟩ :=
    gb10_ptrue_pattern_value q sX sel ready phase inv.1.1.2.1.2 matchedX inv t dec
  have memory := gb10_ptrue_decode_memory q sX sel ready phase inv.1.1.2.1.2 matchedX inv t dec
  rw [SveFetchExample.length_frame H reach] at value
  have pu : u.regs._P = s.regs._P := by rw [regs]; exact hp0
  refine ⟨obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,?_,?_,
    ⟨pa,update,tr,mt.trans (memory.trans hm)⟩,x,u,t,word.trans eq,pu,value,pred,?_⟩
  · obtain ⟨_,_,_,_,v⟩ := value
    rw [gpr,v,regs]
    exact g
  · obtain ⟨_,_,_,_,v⟩ := value
    rw [vec,v,regs]
    exact hz
  · obtain ⟨init,zero,_,_,v⟩ := value
    refine ⟨init,zero,?_⟩
    rw [pred,v]
    simp only [Write.updateP,pu]

end IsaWitness.Chip.GB10
end
