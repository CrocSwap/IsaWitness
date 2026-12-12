/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Access
import IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Model
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Base.Draw

public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

open MemStep SimdLength SimdAccess

private theorem checked (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem after_run (x : Fields) (vl n p q : Nat) (mask : BitVec p) (b : BitVec 64)
    (s : State) (h : MemReady s) (len : (vl : Int) = lengthAt s.regs) (bound : p * 8 ≤ vl)
    (hn : n = vl) (hq : q = p) :
    modelAfter x vl n p (Sail.BitVec.castWidth mask : BitVec q) b s =
      (Prog.choose 5924 (.bits vl) fun init =>
        .choose 5925 (.bits 8) fun data =>
          .choose 5926 (.bits 64) fun off => access x mask init data b off).run s := by
  subst n q
  let t := bumpState 5924 s
  let u := bumpState 5925 t
  let v := bumpState 5926 u
  obtain ⟨init, hi⟩ := undef_pure (.bits vl) trivial (nextLabel 5924 s) t
  obtain ⟨data, hd⟩ := undef_pure (.bits 8) trivial (nextLabel 5925 t) u
  obtain ⟨off, ho⟩ := undef_pure (.bits 64) trivial (nextLabel 5926 u) v
  simp only [Undef.run, t, u, v] at hi hd ho
  simp only [modelAfter, Prog.run_choose, Undef.run, bind, EStateM.bind, occLabel_run,
    Functor.map, EStateM.map, hi, hd, ho, Sail.BitVec.castWidth_eq]
  exact access_run x mask init data b off v (ready h rfl) len bound

theorem finish_run (x : Fields) (vl : Nat) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) :
    modelFinish x vl s = (finish x vl).run s := by
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  have hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8 := by
    rw [← len, checked]
    change (Sail.Int.toNatChecked ((vl : Int) / 8) : Int) = (vl : Int) / 8
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega), Int.toNat_of_nonneg (by omega)]
  have bound : p * 8 ≤ vl := by
    rw [← len, checked] at hp
    change (p : Int) = (vl : Int) / 8 at hp
    omega
  let t := bumpState 5923 s
  let u := BtiStep.bumpsState (lengthSites (streaming t.regs) t.regs) t
  have same : u.regs = s.regs := BtiStep.bumpsState_regs _ _
  obtain ⟨b,hb⟩ := undef_pure (.bits 64) trivial (nextLabel 5923 s) t
  have read := pRead_run (pg x) p t (config (ready h rfl)) hp
  simp only [Undef.run, t, p] at hb read
  unfold finish
  rw [Prog.run_choose]
  simp only [modelFinish, Undef.run, readSized_run, bind, EStateM.bind,
    occLabel_run, Functor.map, EStateM.map, hb, read]
  exact after_run x vl (Sail.Int.toNatChecked vl) p (Sail.Int.toNatChecked p) (pValue (pg x) p t.regs) b u (ready h same)
    (by rw [same]; exact len) bound (checked vl) (checked p)

end IsaWitness.Std.Forms.Sve.Ld1bBr
end
