/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bActiveByte
public import IsaWitness.Chip.GB10.Ld1bInactiveByte
import all IsaWitness.Chip.GB10.Ld1bInactiveByte
import all IsaWitness.Chip.GB10.Ld1bInactiveMask
import all IsaWitness.Chip.GB10.Ld1bBiEmptyWalk
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveFirstActive
public import IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Completed
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

open Sail.ConcurrencyInterfaceV1

theorem gb10_ld1b_byte_result {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ (drawn : __InstrEnc × BitVec 32) (sF sX t post : State) (x : Fields), ReachExec s sF sX drawn w ∧ encode x = w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      PMUEvent PMU_EVENT_INST_RETIRED t = .ok () post ∧ userEnd post = .ok () final ∧
      (∃ value, final.regs._Z = (SimdReg.updateZ (zt x) value sX.regs)._Z) ∧
      let vl := (lengthAt sX.regs).toNat
      let lanes := Ld1bRegistry.predicateSize vl
      let mask := pValue (pg x) lanes sX.regs
      ∃ (v : State) (ptr : BitVec 64) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        v.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ v.mem = sX.mem ∧
        (Mask.anyActive mask 8 = true → ptr = Bytes.base x.rn sX.regs) ∧
        let addr := address x.imm4.toInt lanes ptr
        let desc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs
        (load mask (zt x) lanes addr desc data init).run v = .ok () t ∧
        ∃ u : State, t.events = u.events ∧
          ∀ j : Nat, j < lanes →
          (Mask.active mask 8 j = false ∧ (final.regs._Z[zt x]).extractLsb' (8*j) 8 = 0#8) ∨
          (Mask.active mask 8 j = true ∧
          let pre := (List.range' 0 j).filter fun i : Nat => Mask.active mask 8 i
          ∃ (before after : State) (tail : List Nat),
            ((List.range' 0 lanes).filter fun i : Nat => Mask.active mask 8 i) = pre ++ j :: tail ∧
            Completed (fun i => Mem_read (addr i) 1 desc) pre v before ∧
            Mem_read (addr j) 1 desc before = .ok ((final.regs._Z[zt x]).extractLsb' (8*j) 8) after ∧
            Completed (fun i => Mem_read (addr i) 1 desc) tail after u) := by
  obtain ⟨drawn,sF,sX,t,post,x,reach,enc,dec,pmu,done,vec,
      v,ptr,seed,init,data,vr,vm,hptr,loaded,u,ev,active⟩ :=
    gb10_ld1b_active_byte H matched aligned view site ok user
  obtain ⟨_,_,other,_,_,y,reach',enc',_,_,_,_,inactive⟩ :=
    gb10_ld1b_inactive_byte H matched aligned view site ok user
  have same : y = x := encode_inj (enc'.trans enc.symm)
  subst y
  refine ⟨drawn,sF,sX,t,post,x,reach,enc,dec,pmu,done,vec,v,ptr,seed,init,data,vr,vm,hptr,
    loaded,u,ev,?_⟩
  intro j hj
  let lanes := Ld1bRegistry.predicateSize (lengthAt sX.regs).toNat
  cases act : Mask.active (pValue (pg x) lanes sX.regs) 8 j
  · refine .inl ⟨rfl,?_⟩
    have len := (SveFetchExample.length_frame H reach').trans (SveFetchExample.length_frame H reach).symm
    have pred := (SveFetchExample.predicate_frame H reach').trans (SveFetchExample.predicate_frame H reach).symm
    apply inactive j
    · rw [len]
      exact hj
    · unfold pValue
      rw [len,pred]
      exact act
  · exact .inr ⟨rfl,active j hj act⟩

end IsaWitness.Chip.GB10
end
