/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Sync
public import IsaWitness.Release.TwoRun.Simd.Load

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate (target)
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur

/-- Supply a common address, descriptor and low pre-read states from entry
conditions. The memory semantics still have to establish a pair at this call. -/
theorem ldur_request (x : Fields) (n : Nat)
    {S : SLab} {s t : State}
    (hr : UserReady form s) (hr' : UserReady form t)
    (h : Stable S form.seeIndex (target x.rt)) (hs : SLow S s t)
    (hf : s.regs.FeatureImpl = t.regs.FeatureImpl)
    (hb : s.regs.bank_BitVec_64 = t.regs.bank_BitVec_64)
    (ht : s.regs.TSTATE = t.regs.TSTATE) (hm : s.regs.PSTATE.SM = t.regs.PSTATE.SM)
    (base : (if x.rn.toNat = 31 then s.regs.SP_EL0 else Forms.AddSubShift.rd64 x.rn s.regs) =
      (if x.rn.toNat = 31 then t.regs.SP_EL0 else Forms.AddSubShift.rd64 x.rn t.regs)) :
    let a := seen form.seeIndex s
    let b := seen form.seeIndex t
    SLow S (readStart x.rn a) (readStart x.rn b) ∧
    loadAddress x.rn x.imm a.regs = loadAddress x.rn x.imm b.regs ∧
    loadDescriptor x.rn a = loadDescriptor x.rn b ∧
    loadRead n x.rn x.imm a = loadRead n x.rn x.imm b := by
  exact read_sync x.rn x.imm n h.occ (slow_seen h hs) hf hb ht
    (hr.el0.trans hr'.el0.symm) hm base

end IsaWitness.Release.TwoRun.Simd
