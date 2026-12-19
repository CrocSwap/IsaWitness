/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadSuccess

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

private def ReturnVA (va : BitVec 64) (m : SailM AddressDescriptor) : Prop :=
  ∀ s ad t, m s = .ok ad t → ad.vaddress = va

private theorem rva_bind {α : Type} {va : BitVec 64} {x : SailM α} {k : α → SailM AddressDescriptor}
    (hk : ∀ a, ReturnVA va (k a)) : ReturnVA va (x >>= k) :=
  fun s ad t h => by obtain ⟨a, u, _, ok⟩ := bind_ok_elim h; exact hk a u ad t ok

private theorem rva_ite {va : BitVec 64} (c : Prop) [Decidable c] {t e : SailM AddressDescriptor}
    (ht : ReturnVA va t) (he : ReturnVA va e) : ReturnVA va (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht
  · exact he

/-- `AArch64_TranslateAddress va` always returns `ad.vaddress = va`. -/
theorem translateAddress_vaddress (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int) (s t : State) (ad : AddressDescriptor)
    (h : AArch64_TranslateAddress va acc aligned size s = .ok ad t) :
    ad.vaddress = va := by
  have hR : ReturnVA va (AArch64_TranslateAddress va acc aligned size) := by
    unfold AArch64_TranslateAddress
    refine rva_bind fun w1 => ?_
    dsimp only
    refine rva_ite _
      (rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_bind fun _ => rva_ite _
          (rva_bind fun _ => rva_bind fun _ => fun _ _ _ hp => by
            obtain ⟨rfl, _⟩ := pure_ok_elim hp; rfl)
          (rva_bind fun _ => fun _ _ _ hp => by
            obtain ⟨rfl, _⟩ := pure_ok_elim hp; rfl))
      (rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_ite _
          (rva_bind fun _ => rva_bind fun _ => fun _ _ _ hp => by
            obtain ⟨rfl, _⟩ := pure_ok_elim hp; rfl)
          (rva_bind fun _ => fun _ _ _ hp => by
            obtain ⟨rfl, _⟩ := pure_ok_elim hp; rfl))
  exact hR s ad t h


theorem readGateEnd {α : Type} {c : Bool} {k : PUnit → SailM α} {s t : State} {v : α}
    {va : BitVec 64} {n : Int} {msg1 msg2 : String}
    (h : (if c then
      (do let b ← AllInAlignedQuantity va n 16; ArmFull.assert b msg1) >>= k
      else ArmFull.assert (IsAligned__1 va n) msg2 >>= k) s = .ok v t) :
    k () s = .ok v t := by
  split at h
  · obtain ⟨_, u, first, rest⟩ := bind_ok_elim h
    obtain ⟨_, w, qty, check⟩ := bind_ok_elim first
    unfold AllInAlignedQuantity at qty
    obtain ⟨_, z, chk, hv⟩ := bind_ok_elim qty
    obtain ⟨_, rfl⟩ := assert_ok_elim _ _ chk
    obtain ⟨_, rfl⟩ := pure_ok_elim hv
    obtain ⟨_, rfl⟩ := assert_ok_elim _ _ check
    exact rest
  · obtain ⟨_, u, check, rest⟩ := bind_ok_elim h
    obtain ⟨_, rfl⟩ := assert_ok_elim _ _ check
    exact rest

theorem frameOfReadDraw {α : Type} {m : SailM α} (ok : FrameOk m) {s t : State} {v : α}
    (h : m s = .ok v t) : Frame s t := by
  obtain ⟨_, _, run, frame⟩ := ok s
  rw [h] at run
  cases run
  exact frame

theorem readDataPage [IsaWitness.ModelIface.Step.StepFacts]
    {pa : BitVec 56} (h : isMMIO pa.toNat = false) :
    ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb pa 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false) ∧
    ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb pa 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp h
  exact ⟨slice_ne _ _ (by exact beq_eq_false_iff_ne.mp gic),
    slice_ne _ _ (by exact beq_eq_false_iff_ne.mp uart)⟩

end IsaWitness.Std.Leak.TypedMem
