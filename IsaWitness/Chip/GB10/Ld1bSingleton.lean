/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem lowFold {p n : Nat} (m : BitVec p) (addr : Int → BitVec 64)
    (d : AccessDescriptor) (count start : Nat) (a b : BitVec n) (s u : State)
    (fits : 8*(start+count) ≤ n) (pos : 0 < start)
    (ok : ((List.range' start count).foldlM (m := SailM) (fun v (i : Nat) =>
      if Mask.active m 8 i then do
        let x ← Mem_read (addr i) 1 d
        pure (Fill.put i x v)
      else pure (Fill.put i 0#8 v)) a) s = .ok b u) :
    b.extractLsb' 0 8 = a.extractLsb' 0 8 := by
  induction count generalizing start a s with
  | zero =>
    change (EStateM.Result.ok a s : EStateM.Result _ _ _) = .ok b u at ok
    cases ok
    rfl
  | succ k ih =>
    rw [List.range', List.foldlM_cons] at ok
    have step (x : BitVec 8) :
        (Fill.put start x a).extractLsb' 0 8 = a.extractLsb' 0 8 :=
      (putByte a start 0 x (by omega) (by omega)).trans (ite_eq_right (by omega))
    cases act : Mask.active m 8 start
    · simp only [act,Bool.false_eq_true,ite_false,bind,EStateM.bind,pure,EStateM.pure] at ok
      exact (ih (start+1) _ s (by omega) (by omega) ok).trans (step _)
    · simp only [act,ite_true,bind,EStateM.bind,pure,EStateM.pure] at ok
      cases rd : Mem_read (addr start) 1 d s with
      | error => rw [rd] at ok; cases ok
      | ok x t =>
        rw [rd] at ok
        exact (ih (start+1) _ t (by omega) (by omega) ok).trans (step _)

private theorem lowUpdate {n : Nat} (old : BitVec 2048) (v : BitVec n)
    (upper : Bool) (covers : 128 ≤ n) :
    (SimdReg.updatedZValue old v n upper).extractLsb' 0 8 = v.extractLsb' 0 8 := by
  have h := SimdReg.updatedZValue_vlow old v n (by omega) upper
  have eq := congrArg (fun x : BitVec 128 => x.extractLsb' 0 8) h
  have low : (v.zeroExtend 128).extractLsb' 0 8 = v.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.zeroExtend,hi,show i < 128 by omega,show i < n by omega]
  simpa using eq.trans low

private theorem firstResult {p n : Nat} (m : BitVec p) (addr : Int → BitVec 64)
    (d : AccessDescriptor) (a b : BitVec n) (s u : State)
    (fits : 8*p ≤ n)
    (single : ((List.range' 0 p).filter fun i : Nat => Mask.active m 8 i) = [0])
    (reads : Completed (fun i => Mem_read (addr i) 1 d) [0] s u)
    (ok : ((List.range' 0 p).foldlM (m := SailM) (fun v (i : Nat) =>
      if Mask.active m 8 i then do
        let x ← Mem_read (addr i) 1 d
        pure (Fill.put i x v)
      else pure (Fill.put i 0#8 v)) a) s = .ok b u) :
    Mem_read (addr 0) 1 d s = .ok (b.extractLsb' 0 8) u ∧
      ∀ j : Nat, 0 < j → j < p → b.extractLsb' (8*j) 8 = 0#8 := by
  constructor
  · have ha := (List.mem_filter.mp (show 0 ∈ (List.range' 0 p).filter (fun i : Nat => Mask.active m 8 i)
        by rw [single]; simp)).2
    cases p with
    | zero => simp at single
    | succ k =>
      cases reads with
      | @cons _ _ _ x _ _ rd rest =>
        cases rest
        rw [List.range',List.foldlM_cons] at ok
        simp only [ha,ite_true,bind,EStateM.bind,pure,EStateM.pure,rd] at ok
        have low := lowFold m addr d k 1 (Fill.put 0 x a) b u u (by omega) (by decide) ok
        rw [low,show (Fill.put 0 x a).extractLsb' 0 8 = x from
          (putByte a 0 0 x (by omega) (by omega)).trans (by rfl)]
        exact rd
  · intro j pos bound
    have off : Mask.active m 8 j = false := by
      cases e : Mask.active m 8 j
      · rfl
      have mem : j ∈ (List.range' 0 p).filter (fun i : Nat => Mask.active m 8 i) := List.mem_filter.mpr (show j ∈ List.range' 0 p ∧ Mask.active m 8 j = true
        from ⟨by simp [List.mem_range',bound],e⟩)
      rw [single,List.mem_singleton] at mem
      omega
    exact inactiveFold m addr d p 0 j a b s u (by omega) (by omega) (by intro h; omega) off ok

theorem gb10_ld1b_singleton {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (one : let n := Ld1bRegistry.predicateSize (lengthAt s.regs).toNat
      let m := pValue ⟨(w.extractLsb' 10 3).toNat, by have := (w.extractLsb' 10 3).isLt; omega⟩ n s.regs
      ((List.range' 0 n).filter fun i : Nat => Mask.active m 8 i) = [0])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ (drawn : __InstrEnc × BitVec 32) (sF sX t post : State) (x : Fields),
      ReachExec s sF sX drawn w ∧ encode x = w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      PMUEvent PMU_EVENT_INST_RETIRED t = .ok () post ∧ userEnd post = .ok () final ∧
      let lanes := Ld1bRegistry.predicateSize (lengthAt sX.regs).toNat
      let m := pValue (pg x) lanes sX.regs
      let addr := address x.imm4.toInt lanes (Bytes.base x.rn sX.regs)
      ∃ (v : State) (seed : AccessDescriptor) (u : State),
        let desc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed v.regs
        v.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ v.mem = sX.mem ∧
        ((List.range' 0 lanes).filter fun j : Nat => Mask.active m 8 j) = [0] ∧
        Completed (fun j => Mem_read (addr j) 1 desc) [0] v u ∧ t.events = u.events ∧
        Mem_read (addr 0) 1 desc v = .ok ((final.regs._Z[zt x]).extractLsb' 0 8) u ∧
        ∀ j : Nat, 0 < j → j < lanes → (final.regs._Z[zt x]).extractLsb' (8*j) 8 = 0#8 := by
  obtain ⟨drawn,sF,sX,t,post,x,reach,word,dec,pmu,done,_,v,ptr,seed,init,data,vr,vm,hptr,_,u,
    result,reads,ev,fold,_,upper,regs⟩ := gb10_ld1bBi_load_trace H matched aligned view site ok user
  let n := (lengthAt sX.regs).toNat
  let p := Ld1bRegistry.predicateSize n
  let m := pValue (pg x) p sX.regs
  have single : ((List.range' 0 p).filter fun j : Nat => Mask.active m 8 j) = [0] := by
    unfold m p n
    rw [SveFetchExample.length_frame H reach]
    unfold pValue
    rw [SveFetchExample.predicate_frame H reach]
    simp only [← word,field_pg] at one
    exact one
  have on : Mask.anyActive m 8 = true := by
    cases e : Mask.anyActive m 8
    · have mem : 0 ∈ (List.range' 0 p).filter (fun j : Nat => Mask.active m 8 j) := by rw [single]; simp
      obtain ⟨pos,hit⟩ := List.mem_filter.mp mem
      have miss := sve_inactive_mask m 8 e 0 (by rw [byte_count]; simpa [List.mem_range'] using pos)
      rw [miss] at hit
      contradiction
    · rfl
  have actual := hptr on
  subst ptr
  rw [single] at reads
  have fits : 8 * p ≤ n := by
    change 8 * Sail.Int.toNatChecked ((n : Int) / 8) ≤ n
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  have covers : 128 ≤ n := by
    have h : ValidImplementedVectorLength (lengthAt sX.regs) := roundedLength_valid _ _
    simp only [ValidImplementedVectorLength,List.mem_cons,List.not_mem_nil,or_false] at h
    unfold n
    rcases h with h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨low,rest⟩ := firstResult m _ _ init result v u fits single reads fold
  refine ⟨drawn,sF,sX,t,post,x,reach,word,dec,pmu,done,v,seed,u,vr,vm,single,reads,ev,?_,?_⟩
  · rw [regs,ld1b_read_destination,lowUpdate _ _ _ covers]
    exact low
  · intro j pos bound
    change j < p at bound
    rw [regs,ld1b_read_destination]
    exact updatedZero _ result upper j (by change 8*j+8 ≤ n; omega) (rest j pos bound)

end IsaWitness.Chip.GB10
end
