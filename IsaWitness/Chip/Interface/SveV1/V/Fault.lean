/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte
public import IsaWitness.Cycle.Interface.SveV1.C

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model UserView SimdLength
set_option autoImplicit false

/-- Entry evidence for the four libc instructions. Byte faults retain the actual
finish state and active lane, including the completed store prefix. -/
def SiteFault (k : DeltaKey) (w : BitVec 32) (x z : State) : Prop :=
  let entry := Register.SEE.set k.desc.see x.regs
  let vl := (lengthAt x.regs).toNat
  (k = .cntb ∧ SveGateReceipt entry z) ∨
  (k = .whilelo ∧ SveGateReceipt entry z) ∨
  (k = .ld1bBi ∧ (SveGateReceipt entry z ∨
    ∃ (a : Ld1bBi.Fields) (u : State), Ld1bBi.encode a = w ∧
      u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
      (Ld1bBi.finish a vl).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Ld1bBi.AbortTrace a vl u z)) ∨
  (k = .st1bBi ∧ (SveGateReceipt entry z ∨
    ∃ (a : St1bBi.Fields) (u : State), St1bBi.encode a = w ∧ St1bBi.width a = 8 ∧
      a.rn.toNat ≠ 31 ∧ u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
      (St1bBi.finish a vl).run u = .error (.User (.Error_ExceptionTaken ())) z ∧
      St1bBi.St1bBiFault a vl u z))

end IsaWitness.Std.SveV1
