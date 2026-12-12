/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBr.Model
public import IsaWitness.Std.Forms.Sve.Bytes.Descriptor
import IsaWitness.Std.Forms.Sve.Bytes.BaseRun
import IsaWitness.Std.Forms.Sve.Bytes.StoreRun
import IsaWitness.Std.Forms.Sve.Bytes.StoreBounds
import IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Forms.Sve.St1bBr.Model
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields

public section
namespace IsaWitness.Std.Forms.Sve.St1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

open MemStep SimdLength

theorem width_valid (x : Fields) : width x ∈ [8,16,32,64] := by
  have h : ∀ a : BitVec 2, Sail.Int.toNatChecked (Int.shiftl 8 a.toNat) ∈ [8,16,32,64] := by decide
  exact h x.size

theorem access_run {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl)
    (b off : BitVec 64) (s : State) (h : MemReady s)
    (len : (vl : Int) = lengthAt s.regs) (hp : p = Sail.Int.toNatChecked (Int.ediv vl 8)) :
    modelAccess x mask init b off s = (access x mask init b off).run s := by
  let run := fun (d : AccessDescriptor) (v : BitVec 64 × BitVec 64 × BitVec vl) =>
    modelStore mask v.2.2 (width x) (lanes x vl) (address (v.1, v.2.1)) d
  refine descriptor_run mask (width x) .MemOp_STORE true
    (fun d active => modelBase x.rn active (b, off, init) (fetch x vl) >>= run d)
    (fun d active => selectBase x.rn active (transfer x mask d (b,off) init)
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
        readSized (zValue (zt x) vl) (transfer x mask d (ptr,v))))
    s h (width_valid x) ?_
  intro d active t ht
  obtain ⟨bound,bits⟩ := store_bounds vl (width x) p hp (width_valid x)
  have ok (ptr : BitVec 64 × BitVec 64) (src : BitVec vl) (u : State) :=
    store_run mask src (width x) (lanes x vl) (address ptr)
      d u (width_valid x) bound bits
  refine base_run x.rn active (b,off,init) (fetch x vl) (run d)
    _ _ t (config (ready h ht)) (fun u _ => ok (b,off) init u) ?_
  intro u hu
  have cfg := config (ready h (hu.trans ht))
  have hr := zRead_run (zt x) vl u cfg (by rw [hu, ht]; exact len)
  simp only [fetch, bind, EStateM.bind, readBase_run x.rn u cfg, Regs.x_read64_total_spec _ _ x.rm.isLt,
    Prog.run_peek, readSized_run,
    Functor.map, EStateM.map, hr, Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  exact ok (base x.rn u.regs, offset x.rm u.regs) (zValue (zt x) vl u.regs) _

end IsaWitness.Std.Forms.Sve.St1bBr
end
