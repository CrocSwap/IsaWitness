/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedAbort.Walk
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedAbort.Shape

public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Exception
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false

private theorem advance {α β : Type} {m : SailM α} {k : α → SailM β}
    {s t : State} {a : α} (ok : m s = .ok a t) : (m >>= k) s = k a t := by
  simp only [bind, EStateM.bind, ok]

private theorem singleError {z : State}
    (tr : AArch64_TranslateAddress va acc true 1 cut = .ok desc pre)
    (fault : IsFault desc = true)
    (ab : AArch64_Abort va desc.fault pre = .error (.User (.Error_ExceptionTaken ())) z) :
    AArch64_MemSingle_read__1 va 1 acc true false first =
      .error (.User (.Error_ExceptionTaken ())) z := by
  unfold AArch64_MemSingle_read__1
  have sizeOk : ArmFull.assert
      ((1 == 1) || ((1 == 2) || ((1 == 4) || ((1 == 8) || (1 == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" first = .ok () first := by rfl
  rw [advance sizeOk]
  let draw : SailM (BitVec 8) := do
    let l ← PreSail.occLabel 1631
    Sail.BitVec.castWidth <$> undefined_bitvector_at l (Sail.Int.toNatChecked ((1 : Int) * 8))
  let d := match draw first with | .ok v _ => v | _ => 0
  have drawn : draw first = .ok d cut := by rfl
  erw [advance drawn]
  dsimp only
  have on : HaveLSE2Ext () cut = .ok true cut := by rfl
  rw [advance on]
  simp only [↓reduceIte]
  have gate : (do
      let b ← AllInAlignedQuantity va 1 16
      ArmFull.assert b "sail-inputs/03-v8_base.sail:27991.54-27991.55") cut = .ok () cut := by rfl
  erw [advance gate]
  have tag : (do pure ((← HaveMTE2Ext ()) && acc.tagchecked) : SailM Bool) cut =
      .ok false cut := by rfl
  erw [advance tag]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  erw [advance tr]
  simp only [fault, ↓reduceIte, bind, EStateM.bind, ab]

private theorem memError {z : State}
    (ab : AArch64_MemSingle_read__1 va 1 acc true false first =
      .error (.User (.Error_ExceptionTaken ())) z) :
    Mem_read va 1 acc u = .error (.User (.Error_ExceptionTaken ())) z := by
  have al : IsAligned__1 va (↑(1 : Nat) : Int) = true := by decide +kernel
  simp only [Mem_read, Mem_read__2, al, Bool.not_true, Bool.false_eq_true,
    show (1 == 1) = true by rfl, show ((1 : Nat) == 16) = false by rfl,
    Bool.true_or, Bool.and_false, Bool.false_and, ite_false, ite_true,
    ArmFull.assert, PreSail.assert, pure_bind, Sail.BitVec.castWidth_eq]
  simp only [ite_self, bind_assoc]
  generalize AArch64_MemSingle_read__1 va 1 acc true false = read at ab ⊢
  let body : SailM (BitVec 8) := do
    let v ← (Sail.BitVec.castWidth (m := 8) <$> read)
    let big ← BigEndian acc.acctype
    pure (if big then reverse_endianness v else v)
  change (Sail.BitVec.castWidth (m := 8) <$> body : SailM (BitVec 8)) first = _
  simp only [body, Functor.map, EStateM.map, bind, EStateM.bind, ab]

theorem readFault {z : State}
    (ab : AArch64_Abort va desc.fault pre = .error (.User (.Error_ExceptionTaken ())) z) :
    Mem_read va 1 acc u = .error (.User (.Error_ExceptionTaken ())) z :=
  memError (singleError translated failed ab)

end IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte
end
