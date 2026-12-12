/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bLoadReads
public import IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Chip.GB10.Ld1bBiEmptyWalk
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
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

private theorem putByte {n : Nat} (a : BitVec n) (i j : Nat) (v : BitVec 8)
    (hi : 8 * i+8 ≤ n) (hj : 8*j+8 ≤ n) :
    (Fill.put i v a).extractLsb' (8*j) 8 = if j = i then v else a.extractLsb' (8*j) 8 := by
  unfold Fill.put
  rw [Sail.BitVec.castWidth_eq]
  have h : Sail.Int.toNatChecked ((((i : Int) +i 1) *i (8 : Nat)) -i 1) = 8 * i + 7 := by
    change Sail.Int.toNatChecked (((i : Int) + 1) * 8 - 1) = _
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  have l : Sail.Int.toNatChecked ((i : Int) *i (8 : Nat)) = 8 * i := by
    change Sail.Int.toNatChecked ((i : Int) * 8) = _
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  rw [Mem.Store.updateSubrange_byte' a _ _ i j _ h l hi hj]
  split
  · have aux {k : Nat} (hk : k = 8) : BitVec.cast hk (Sail.BitVec.castWidth (m := k) v) = v := by
      subst k
      rw [Sail.BitVec.castWidth_eq]
      rfl
    exact aux _
  · rfl

private theorem inactiveFold {p n : Nat} (m : BitVec p) (addr : Int → BitVec 64)
    (d : AccessDescriptor) (count start j : Nat) (a b : BitVec n) (s u : State)
    (fits : 8*(start+count) ≤ n) (hj : j < start+count)
    (prior : j < start → a.extractLsb' (8*j) 8 = 0#8) (inactive : Mask.active m 8 j = false)
    (ok : ((List.range' start count).foldlM (m := SailM) (fun v (i : Nat) =>
      if Mask.active m 8 i then do
        let x ← Mem_read (addr i) 1 d
        pure (Fill.put i x v)
      else pure (Fill.put i 0#8 v)) a) s = .ok b u) :
    b.extractLsb' (8*j) 8 = 0#8 := by
  induction count generalizing start a s with
  | zero =>
    change (EStateM.Result.ok a s : EStateM.Result _ _ _) = .ok b u at ok
    cases ok
    exact prior hj
  | succ k ih =>
    rw [List.range', List.foldlM_cons] at ok
    have step (x : BitVec 8) (hz : j = start → x = 0#8) (lt : j < start+1) :
        (Fill.put start x a).extractLsb' (8*j) 8 = 0#8 := by
      rw [putByte a start j x (by omega) (by omega)]
      split
      · exact hz (by assumption)
      · exact prior (by omega)
    cases act : Mask.active m 8 start
    · simp only [act,Bool.false_eq_true,ite_false,bind,EStateM.bind,pure,EStateM.pure] at ok
      exact ih (start+1) _ s (by omega) (by omega) (step 0#8 (fun _ => rfl)) ok
    · simp only [act,ite_true,bind,EStateM.bind,pure,EStateM.pure] at ok
      cases rd : Mem_read (addr start) 1 d s with
      | error => rw [rd] at ok; cases ok
      | ok x t =>
        rw [rd] at ok
        exact ih (start+1) _ t (by omega) (by omega)
          (step x (by intro e; rw [e,act] at inactive; contradiction)) ok

private theorem updatedZero {n : Nat} (old : BitVec 2048) (v : BitVec n)
    (upper : Bool) (j : Nat) (fits : 8*j+8 ≤ n) (zero : v.extractLsb' (8*j) 8 = 0#8) :
    (SimdReg.updatedZValue old v n upper).extractLsb' (8*j) 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz := congrArg (fun x : BitVec 8 => x.getLsbD i) zero
  simp [hi] at hz ⊢
  by_cases bound : 8 * j + i < 2048
  · have last : Sail.Int.toNatChecked ((n : Int) - 1) = n-1 := by
      rw [SimdReg.toNatChecked_nonneg _ (by omega)]
      omega
    have len : Sail.Int.toNatChecked (n : Int) = n := by
      rw [SimdReg.toNatChecked_nonneg _ (by omega)]
      omega
    have width : n - 1 - 0 + 1 = n := by omega
    have idx : 8 * j + i < n := by omega
    have same {k l : Nat} (hk : k = n) (hl : l = n) :
        (Sail.BitVec.castWidth (m := k) (v.setWidth l)).getLsbD (8 * j + i) = false := by
      subst k l
      rw [Sail.BitVec.castWidth_eq]
      simpa using hz
    cases upper
    · simp only [SimdReg.updatedZValue, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.castWidth_eq,
        Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_not,
        BitVec.getLsbD_and, BitVec.shiftLeft_zero, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
      have inside : 8 * j + i < Sail.Int.toNatChecked ((n : Int) - 1) + 1 := by omega
      simp [bound,inside]
      rw [← BitVec.getLsbD_eq_getElem inside]
      exact same (by omega) len
    · simp only [SimdReg.updatedZValue, ite_true, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        bound,decide_true,Bool.true_and,hz]
  · apply BitVec.getLsbD_of_ge
    omega

theorem ld1b_read_destination (r : Regs) (z : Fin 32) (v : BitVec 2048) :
    (SimdReg.updateZ z v r)._Z[z] = v := by
  simp [SimdReg.updateZ]

theorem gb10_ld1b_inactive_byte {real : Type} [SailReal real]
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
      ∀ j : Nat, j < lanes → Mask.active mask 8 j = false →
        (final.regs._Z[zt x]).extractLsb' (8*j) 8 = 0#8 := by
  obtain ⟨drawn,sF,sX,t,post,x,reach,enc,dec,pmu,done,vec,
      v,ptr,seed,init,data,_,_,_,_,u,result,_,_,fold,_,upper,regs⟩ :=
    gb10_ld1bBi_load_trace H matched aligned view site ok user
  refine ⟨drawn,sF,sX,t,post,x,reach,enc,dec,pmu,done,vec,?_⟩
  intro vl lanes mask j hj inactive
  let n := (lengthAt sX.regs).toNat
  have fits : 8 * Ld1bRegistry.predicateSize n ≤ n := by
    unfold Ld1bRegistry.predicateSize
    change 8 * Sail.Int.toNatChecked ((n : Int) / 8) ≤ n
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  change j < Ld1bRegistry.predicateSize n at hj
  have zero := inactiveFold _ _ _ _ 0 j _ _ _ _ (by simpa using fits)
    (by simpa using hj) (by intro h; omega) inactive fold
  rw [regs,ld1b_read_destination]
  exact updatedZero _ result upper j (by change 8*j+8 ≤ n; omega) zero

end IsaWitness.Chip.GB10
end
