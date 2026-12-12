/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Model
public import IsaWitness.Std.Forms.Sve.Bytes.Descriptor
import IsaWitness.Std.Forms.Sve.Bytes.BaseRun
import IsaWitness.Std.Forms.Sve.Bytes.PairRun
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Model
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields

public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

open MemStep SimdLength

theorem access_run {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl)
    (data : BitVec 8) (b : BitVec 64) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) (bound : p * 8 ≤ vl) :
    modelAccess x p mask init data b s = (access x mask init data b).run s := by
  unfold modelAccess access
  refine descriptor_run mask 8 .MemOp_LOAD (x.rn.toNat != 31)
    (fun d active => modelBase x.rn active b (modelReadBase x.rn) >>= fun ptr =>
      modelLoadPair mask (zt x) p (address x.imm4.toInt p ptr) d data init)
    (fun d active => selectBase x.rn active (transfer x mask init data d b)
      (.peek (base x.rn) (transfer x mask init data d))) s h (by decide) ?_
  intro d active t ht
  have ok (ptr : BitVec 64) (u : State) (hu : u.regs = t.regs) :=
    pair_run mask (zt x) (address x.imm4.toInt p ptr) d data init u
      (config (ready h (hu.trans ht))) (by rw [hu, ht]; exact len) bound
  refine base_run x.rn active b (modelReadBase x.rn)
    (fun ptr => modelLoadPair mask (zt x) p (address x.imm4.toInt p ptr) d data init)
    _ _ t (config (ready h ht)) (ok b) ?_
  intro u hu
  simp only [bind, EStateM.bind, readBase_run x.rn u (config (ready h (hu.trans ht))), Prog.run_peek]
  exact ok (base x.rn u.regs) u hu

end IsaWitness.Std.Forms.Sve.Ld1bBi
end
