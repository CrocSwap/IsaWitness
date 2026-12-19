/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.BackedAtCall
public import IsaWitness.Cycle.Proof.S3V2.TakenInv

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false


open Sail Sail.ConcurrencyInterfaceV1
set_option maxHeartbeats 900000

private theorem applied {α β : Type} {p : SailM α} {s u : State} {v : α}
    (ok : p s = .ok v u) (k : α → SailM β) : (p >>= k) s = k v u := by
  simp only [bind, EStateM.bind, ok]

private theorem endian [mf : IsaWitness.ModelIface.ModelFacts.ForArch]
    (s : State) (k : AccessType) :
    runVal (BigEndian k) s =
      if featureAt s.regs .FEAT_NV2 && k == .AccessType_NV2 then
        some (_get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s.regs) == 1#1)
      else runVal (BigEndian .AccessType_GPR) s := by
  have h (a : AccessType) :
      (do pure ((← HaveNV2Ext ()) && (a == AccessType.AccessType_NV2))) (bumpState 739 s) =
        .ok (featureAt s.regs .FEAT_NV2 && a == .AccessType_NV2) (bumpState 739 s) := by
    unfold HaveNV2Ext
    simp only [bind, EStateM.bind, mf.Model_EndOfDecode.feature_run]
    rfl
  have first : (do let l ← occLabel 739; undefined_bool_at l ()) s =
      .ok (oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState)
        (bumpState 739 s) := rfl
  unfold runVal BigEndian
  rw [applied first, applied first, applied (h k), applied (h .AccessType_GPR)]
  by_cases dev : (featureAt s.regs .FEAT_NV2 && k == .AccessType_NV2) = true
  · rw [ite_eq_left dev, ite_eq_left dev]
    rfl
  · rw [ite_eq_right dev, ite_eq_right dev]
    simp only [show (AccessType.AccessType_GPR == AccessType.AccessType_NV2) = false from rfl,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem data_backed_at_call [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {W : Footprint} {s t : State} (h : DataMemoryBacked s) (inv : ExecInvW W s t) :
    DataMemoryBacked t := by
  apply (backed_at_call h inv).mpr
  have ctrl : Register.SCTLR_EL2.get t.regs = Register.SCTLR_EL2.get s.regs :=
    execInvW_entry_b64' inv .SCTLR_EL2 (by decide)
  have feat : featureAt t.regs .FEAT_NV2 = featureAt s.regs .FEAT_NV2 := by
    unfold featureAt
    rw [execInvW_featureImpl_eq' inv]
  have eq := h.littleEndian .AccessType_NV2
  rw [endian s .AccessType_NV2, h.littleEndian] at eq
  rw [endian t .AccessType_NV2, feat, ctrl, bigEndian_false_of_execInvW' h inv _ rfl]
  exact eq

end IsaWitness.Cycle.Proof.User.Translation
