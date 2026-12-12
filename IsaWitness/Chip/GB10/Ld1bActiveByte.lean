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

private theorem updatedByte {n : Nat} (old : BitVec 2048) (v : BitVec n)
    (upper : Bool) (j : Nat) (fits : 8*j+8 ≤ n) (lim : n ≤ 2048) :
    (SimdReg.updatedZValue old v n upper).extractLsb' (8*j) 8 = v.extractLsb' (8*j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  have bound : 8 * j + i < 2048 := by omega
  · have last : Sail.Int.toNatChecked ((n : Int) - 1) = n-1 := by
      rw [SimdReg.toNatChecked_nonneg _ (by omega)]
      omega
    have len : Sail.Int.toNatChecked (n : Int) = n := by
      rw [SimdReg.toNatChecked_nonneg _ (by omega)]
      omega
    have width : n - 1 - 0 + 1 = n := by omega
    have idx : 8 * j + i < n := by omega
    have same {k l : Nat} (hk : k = n) (hl : l = n) :
        (Sail.BitVec.castWidth (m := k) (v.setWidth l)).getLsbD (8 * j + i) = v.getLsbD (8 * j + i) := by
      subst k l
      rw [Sail.BitVec.castWidth_eq]
      simp
    cases upper
    · simp only [SimdReg.updatedZValue, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq,
        Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_not,
        BitVec.getLsbD_and, BitVec.shiftLeft_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
      have inside : 8 * j + i < Sail.Int.toNatChecked ((n : Int) - 1) + 1 := by omega
      simp only [bound,inside,decide_true,Bool.true_and,BitVec.getLsbD_allOnes,Nat.sub_zero,Bool.not_true,Bool.false_and,Bool.false_or]
      exact same (by omega) len
    · simp only [SimdReg.updatedZValue, ite_true, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        bound,decide_true,Bool.true_and]

private theorem pastFold {p n : Nat} (m : BitVec p) (addr : Int → BitVec 64)
    (d : AccessDescriptor) (count start j : Nat) (a b : BitVec n) (s u : State)
    (fits : 8*(start+count) ≤ n) (pos : j < start)
    (ok : ((List.range' start count).foldlM (m := SailM) (fun v (i : Nat) =>
      if Mask.active m 8 i then do
        let x ← Mem_read (addr i) 1 d
        pure (Fill.put i x v)
      else pure (Fill.put i 0#8 v)) a) s = .ok b u) :
    b.extractLsb' (8*j) 8 = a.extractLsb' (8*j) 8 := by
  induction count generalizing start a s with
  | zero =>
    change (EStateM.Result.ok a s : EStateM.Result _ _ _) = .ok b u at ok
    cases ok
    rfl
  | succ k ih =>
    rw [List.range', List.foldlM_cons] at ok
    have step (x : BitVec 8) :
        (Fill.put start x a).extractLsb' (8*j) 8 = a.extractLsb' (8*j) 8 :=
      (putByte a start j x (by omega) (by omega)).trans (ite_eq_right (by omega))
    cases act : Mask.active m 8 start
    · simp only [act,Bool.false_eq_true,ite_false,bind,EStateM.bind,pure,EStateM.pure] at ok
      exact (ih (start+1) _ s (by omega) (by omega) ok).trans (step _)
    · simp only [act,ite_true,bind,EStateM.bind,pure,EStateM.pure] at ok
      cases rd : Mem_read (addr start) 1 d s with
      | error => rw [rd] at ok; cases ok
      | ok x t =>
        rw [rd] at ok
        exact (ih (start+1) _ t (by omega) (by omega) ok).trans (step _)

private theorem foldAt {p n : Nat} (m : BitVec p) (addr : Int → BitVec 64)
    (d : AccessDescriptor) (count start j : Nat) (a b : BitVec n) (s u : State)
    (fits : 8*(start+count) ≤ n) (lo : start ≤ j) (hi : j < start+count)
    (on : Mask.active m 8 j = true)
    (reads : Completed (fun i => Mem_read (addr i) 1 d)
      ((List.range' start count).filter fun i : Nat => Mask.active m 8 i) s u)
    (ok : ((List.range' start count).foldlM (m := SailM) (fun v (i : Nat) =>
      if Mask.active m 8 i then do
        let x ← Mem_read (addr i) 1 d
        pure (Fill.put i x v)
      else pure (Fill.put i 0#8 v)) a) s = .ok b u) :
    let pre := (List.range' start (j-start)).filter fun i : Nat => Mask.active m 8 i
    ∃ (v r : State) (tail : List Nat),
      ((List.range' start count).filter fun i : Nat => Mask.active m 8 i) = pre ++ j :: tail ∧
      Completed (fun i => Mem_read (addr i) 1 d) pre s v ∧
      Mem_read (addr j) 1 d v = .ok (b.extractLsb' (8*j) 8) r ∧
      Completed (fun i => Mem_read (addr i) 1 d) tail r u := by
  induction count generalizing start a s with
  | zero => omega
  | succ k ih =>
    rw [List.range',List.filter_cons] at reads ⊢
    rw [List.range',List.foldlM_cons] at ok
    by_cases eq : start = j
    · subst start
      simp only [on,ite_true,Nat.sub_self,List.range',List.filter_nil,List.nil_append] at reads ⊢
      cases reads with
      | @cons _ _ _ x r _ rd rest =>
        simp only [on,ite_true,bind,EStateM.bind,pure,EStateM.pure,rd] at ok
        have low := pastFold m addr d k (j+1) j (Fill.put j x a) b r u (by omega) (by omega) ok
        rw [putByte a j j x (by omega) (by omega),ite_eq_left rfl] at low
        exact ⟨s,r,_,rfl,.nil _,by rw [low]; exact rd,rest⟩
    rw [show j-start = (j-(start+1))+1 by omega,List.range',List.filter_cons]
    cases act : Mask.active m 8 start
    · simp only [act,Bool.false_eq_true,ite_false] at reads ok ⊢
      exact ih (start+1) (Fill.put start 0#8 a) s (by omega) (by omega) (by omega) reads ok
    · simp only [act,ite_true] at reads ⊢
      cases reads with
      | @cons _ _ _ x r _ rd rest =>
        simp only [act,ite_true,bind,EStateM.bind,pure,EStateM.pure,rd] at ok
        obtain ⟨v,q,tail,hs,done,hit,after⟩ :=
          ih (start+1) (Fill.put start x a) r (by omega) (by omega) (by omega) rest ok
        exact ⟨v,q,tail,congrArg (List.cons start) hs,.cons rd done,hit,after⟩

theorem gb10_ld1b_active_byte {real : Type} [SailReal real]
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
          ∀ j : Nat, j < lanes → Mask.active mask 8 j = true →
          let pre := (List.range' 0 j).filter fun i : Nat => Mask.active mask 8 i
          ∃ (before after : State) (tail : List Nat),
            ((List.range' 0 lanes).filter fun i : Nat => Mask.active mask 8 i) = pre ++ j :: tail ∧
            Completed (fun i => Mem_read (addr i) 1 desc) pre v before ∧
            Mem_read (addr j) 1 desc before = .ok ((final.regs._Z[zt x]).extractLsb' (8*j) 8) after ∧
            Completed (fun i => Mem_read (addr i) 1 desc) tail after u := by
  obtain ⟨drawn,sF,sX,t,post,x,reach,enc,dec,pmu,done,vec,
      v,ptr,seed,init,data,vr,vm,hptr,loaded,u,result,reads,ev,fold,_,upper,regs⟩ :=
    gb10_ld1bBi_load_trace H matched aligned view site ok user
  refine ⟨drawn,sF,sX,t,post,x,reach,enc,dec,pmu,done,vec,v,ptr,seed,init,data,vr,vm,hptr,
    loaded,u,ev,?_⟩
  intro j hj on
  let n := (lengthAt sX.regs).toNat
  have fits : 8 * Ld1bRegistry.predicateSize n ≤ n := by
    change 8 * Sail.Int.toNatChecked ((n : Int) / 8) ≤ n
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  have lim : n ≤ 2048 := by
    have h : ValidImplementedVectorLength (lengthAt sX.regs) := roundedLength_valid _ _
    simp only [ValidImplementedVectorLength,List.mem_cons,List.not_mem_nil,or_false] at h
    unfold n
    rcases h with h | h | h | h | h <;> rw [h] <;> decide
  change j < Ld1bRegistry.predicateSize n at hj
  obtain ⟨before,after,tail,hs,done,hit,last⟩ :=
    foldAt _ _ _ _ 0 j init result v u (by simpa using fits) (Nat.zero_le j)
      (by simpa using hj) on reads fold
  refine ⟨before,after,tail,hs,done,?_,last⟩
  rw [regs,ld1b_read_destination,updatedByte _ result _ j (by change 8*j+8 ≤ n; omega) lim]
  exact hit

end IsaWitness.Chip.GB10
end
