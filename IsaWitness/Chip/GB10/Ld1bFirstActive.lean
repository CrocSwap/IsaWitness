/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem gb10_ld1bBi_first_active {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (nz : pValue ⟨(w.extractLsb' 10 3).toNat, by have := (w.extractLsb' 10 3).isLt; omega⟩
      (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs ≠ 0)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ (drawn : __InstrEnc × BitVec 32) (sF sX t post : State) (x : Fields),
      ReachExec s sF sX drawn w ∧ encode x = w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      PMUEvent PMU_EVENT_INST_RETIRED t = .ok () post ∧ userEnd post = .ok () final ∧
      let lanes := Ld1bRegistry.predicateSize (lengthAt sX.regs).toNat
      let m := pValue (pg x) lanes sX.regs
      let addr := address x.imm4.toInt lanes (Bytes.base x.rn sX.regs)
      ∃ (v : State) (seed : AccessDescriptor) (i : Nat) (tail : List Nat) (b : BitVec 8) (next u : State),
        let desc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs
        v.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ v.mem = sX.mem ∧
        ((List.range' 0 lanes).filter fun j : Nat => Mask.active m 8 j) = i :: tail ∧
        i < lanes ∧ Mask.active m 8 i = true ∧ (∀ j : Nat, j < i → Mask.active m 8 j = false) ∧
        Mem_read (addr i) 1 desc v = .ok b next ∧
        Completed (fun j => Mem_read (addr j) 1 desc) tail next u ∧ t.events = u.events := by
  obtain ⟨drawn,sF,sX,t,post,x,reach,word,dec,pmu,done,_,v,ptr,seed,_,_,vr,vm,hptr,_,u,_,reads,ev,_⟩ :=
    gb10_ld1bBi_load_trace H matched aligned view site ok user
  have nonzero : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt sX.regs).toNat) sX.regs ≠ 0 := by
    rw [SveFetchExample.length_frame H reach]
    unfold pValue
    rw [SveFetchExample.predicate_frame H reach]
    simp only [← word,field_pg] at nz
    exact nz
  obtain ⟨on,i,tail,head,hi,active,earlier⟩ := sve_first_active _ nonzero
  have actual := hptr on
  subst ptr
  rw [head] at reads
  cases reads with
  | cons first rest =>
    exact ⟨drawn,sF,sX,t,post,x,reach,word,dec,pmu,done,v,seed,i,tail,_,_,u,
      vr,vm,head,hi,active,earlier,first,rest,ev⟩

end IsaWitness.Chip.GB10
end
