/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Model
public import IsaWitness.Std.Forms.Sve.Bytes.Descriptor
import IsaWitness.Std.Forms.Sve.Bytes.BaseRun
import IsaWitness.Std.Forms.Sve.Bytes.PairRun
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Model
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields

public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

open MemStep SimdLength

theorem access_run {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl)
    (data : BitVec 8) (b off : BitVec 64) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) (bound : p * 8 ≤ vl) :
    modelAccess x p mask init data b off s = (access x mask init data b off).run s := by
  let fetch : SailM (BitVec 64 × BitVec 64) := do
    let ptr ← modelReadBase x.rn
    let v ← X_read x.rm.toNat 64
    pure (ptr, v)
  let run := fun (d : AccessDescriptor) (v : BitVec 64 × BitVec 64) =>
    modelLoadPair mask (zt x) p (address v) d data init
  refine descriptor_run mask 8 .MemOp_LOAD true
    (fun d active => modelBase x.rn active (b, off) fetch >>= run d)
    (fun d active => selectBase x.rn active (transfer x mask init data d (b, off))
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v => transfer x mask init data d (ptr,v)))
    s h (by decide) ?_
  intro d active t ht
  have ok (ptr : BitVec 64 × BitVec 64) (u : State) (hu : u.regs = t.regs) :=
    pair_run mask (zt x) (address ptr) d data init u
      (config (ready h (hu.trans ht))) (by rw [hu, ht]; exact len) bound
  refine base_run x.rn active (b, off) fetch (run d)
    _ _ t (config (ready h ht)) (ok (b,off)) ?_
  intro u hu
  simp only [fetch, bind, EStateM.bind, readBase_run x.rn u (config (ready h (hu.trans ht))),
    Regs.x_read64_total_spec _ _ x.rm.isLt, pure, EStateM.pure, Prog.run_peek]
  exact ok (base x.rn u.regs, offset x.rm u.regs) u hu

end IsaWitness.Std.Forms.Sve.Ld1bBr
end
