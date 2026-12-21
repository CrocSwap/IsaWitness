/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Std.SveV1
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Both success and error use a single aligned call, even at a page end.
Choice draws precede the call. The endian query runs only on success. -/
theorem loadCall [IsaWitness.ModelIface.Step.StepFacts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (lse : featureAt s.regs .FEAT_LSE2 = true) :
    ∃ u, Frame s u ∧ Mem_read va 1 acc s =
      (do
        let v ← AArch64_MemSingle_read__1 va 1 acc true false
        let big ← BigEndian acc.acctype
        pure (if big then reverse_endianness v else v) : SailM (BitVec 8)) u := by
  have al := sp.isAligned1_of va 1 (by decide) (Nat.mod_one _)
  have first := FrameOk.bind (FrameOk.occ 1640) (fun l => FrameOk.undefConstraint l)
  have second := FrameOk.bind (FrameOk.occ 1641) (fun l =>
    FrameOk.map (Sail.BitVec.castWidth (m := 8))
      (FrameOk.undefBvAt l (Sail.Int.toNatChecked ((1 : Int) * 8))))
  obtain ⟨_, x, hx, fx⟩ := first s
  obtain ⟨_, u, hu, fu⟩ := second x
  have fr := fx.trans fu
  have on : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, fr.1, lse]
  have q : AllInAlignedQuantity va 1 16 u = .ok true u := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((1 : Int) ≤b 16) _ u = .ok () u by rfl)]
    exact congrArg (fun b => EStateM.Result.ok b u) (quantity_of_byte va)
  have query : (do
      if ← HaveLSE2Ext () then AllInAlignedQuantity va 1 16 else pure false : SailM Bool) u =
      .ok true u := by
    rw [bind_okS on]; exact q
  refine ⟨u, fr, ?_⟩
  have wrap : Mem_read va 1 acc s = Mem_read__2 va 1 acc false false s := by
    change EStateM.map (Sail.BitVec.castWidth (m := 8)) (Mem_read__2 va 1 acc false false) s = _
    unfold EStateM.map
    cases Mem_read__2 va 1 acc false false s <;> simp
  rw [wrap]
  unfold Mem_read__2
  dsimp only
  simp only [show ((1 : Nat) == 16) = false by rfl, al, Bool.not_true, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, ite_false, ite_true, pure_bind, Sail.BitVec.castWidth_eq]
  rw [bind_okS hx]
  erw [bind_okS hu]
  simp only [bind_assoc]
  erw [bind_okS query]
  simp only [ite_true, Functor.map, EStateM.map, bind, EStateM.bind]
  cases AArch64_MemSingle_read__1 va 1 acc true false u <;> rfl

end IsaWitness.Std.SveV1
