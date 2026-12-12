/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.Ld1bBiPatternWalk
public import IsaWitness.Chip.GB10.Ld1bBiStageOneFrame
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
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

open Forms.Sve Forms.Sve.Ld1bBi SimdLength Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

theorem gb10_ld1bBi_pattern_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧
    ∃ (drawn : __InstrEnc × BitVec 32) (sF sX t post : State) (x : Fields),
      ReachExec s sF sX drawn w ∧ encode x = w ∧
      (∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
        sX.mem = applyUpdate c.ee s.mem update) ∧
      sX.regs.gpr = s.regs.gpr ∧ sX.regs._P = s.regs._P ∧ sX.regs._Z = s.regs._Z ∧
      lengthAt sX.regs = lengthAt s.regs ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      PMUEvent PMU_EVENT_INST_RETIRED t = .ok () post ∧ userEnd post = .ok () final ∧
      final.regs._Z = t.regs._Z ∧ final.mem = t.mem ∧ final.tags = t.tags ∧
      (∃ value, t.regs._Z = (SimdReg.updateZ (zt x) value sX.regs)._Z) ∧
      let vl := (lengthAt sX.regs).toNat
      let lanes := Ld1bRegistry.predicateSize vl
      let mask := pValue (pg x) lanes sX.regs
      ∃ (v : State) (ptr : BitVec 64) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        v.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ v.mem = sX.mem ∧
        (Mask.anyActive mask 8 = true → ptr = Bytes.base x.rn sX.regs) ∧
        let addr := address x.imm4.toInt lanes ptr
        let desc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs
        (load mask (zt x) lanes addr desc data init).run v = .ok () t ∧
        ∃ (u : State) (result : BitVec vl), Completed (fun i => Mem_read (addr i) 1 desc)
          ((List.range' 0 lanes).filter fun i => Mask.active mask 8 i) v u ∧ t.events = u.events ∧
          ((List.range' 0 lanes).foldlM (m := SailM) (fun a (i : Nat) =>
            if Mask.active mask 8 i then do
              let b ← Mem_read (addr i) 1 desc
              pure (Fill.put i b a)
            else pure (Fill.put i 0#8 a)) init) v = .ok result u ∧
          (Write.writeZ (zt x) result).run u = .ok () t ∧
          ∃ upper : Bool, t.regs = SimdReg.updateZ (zt x)
          (SimdReg.updatedZValue (u.regs._Z[(zt x).val]'(zt x).isLt) result vl upper) u.regs := by
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨obs,drawn,sF,sX,reach,_,t,post,dec,pmu,done,_,gpr,pred,vec,mt,tags⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨fetch,g,pr,z⟩ := sve_stage_one_entry H reach aligned view
  have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
  have mtX := sve_fetch_match H reach matched
  have dq := dec
  rw [← eq] at dq
  have latch := inv.1.1.2.1.2
  obtain ⟨x,word,walk⟩ := gb10_ld1bBi_pattern_walk q sX sel ready phase latch mtX ram access inv t dq
  obtain ⟨fg,fp⟩ := gb10_ld1bBi_stage_one_frame q sX sel ready phase latch mtX ram access inv t dq
  exact ⟨obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,
    gpr.trans (fg.trans g),pred.trans (fp.trans pr),drawn,sF,sX,t,post,x,reach,word.trans eq,
    fetch,g,pr,z,SveFetchExample.length_frame H reach,dec,pmu,done,vec,mt,tags,walk⟩

end IsaWitness.Chip.GB10
end
