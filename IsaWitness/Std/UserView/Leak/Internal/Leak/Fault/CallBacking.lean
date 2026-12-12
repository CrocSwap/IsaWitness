/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem applied {α β : Type} {p : SailM α} {s u : State} {v : α}
    (ok : p s = .ok v u) (k : α → SailM β) : (p >>= k) s = k v u := by
  simp only [bind, EStateM.bind, ok]

private theorem endian (s : State) (k : AccessType) :
    runVal (BigEndian k) s =
      if featureAt s.regs .FEAT_NV2 && k == .AccessType_NV2 then
        some (_get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s.regs) == 1#1)
      else runVal (BigEndian .AccessType_GPR) s := by
  have h (a : AccessType) : (do pure ((← HaveNV2Ext ()) && (a == AccessType.AccessType_NV2))) (bumpState 739 s) =
      .ok (featureAt s.regs .FEAT_NV2 && a == .AccessType_NV2) (bumpState 739 s) := by
    unfold HaveNV2Ext
    simp only [bind, EStateM.bind, feature_run]
    rfl
  have first : (do let l ← occLabel 739; undefined_bool_at l ()) s =
      .ok (oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState) (bumpState 739 s) := rfl
  unfold runVal BigEndian
  rw [applied first, applied first, applied (h k), applied (h .AccessType_GPR)]
  by_cases dev : (featureAt s.regs .FEAT_NV2 && k == .AccessType_NV2) = true
  · rw [ite_eq_left dev, ite_eq_left dev]; rfl
  · rw [ite_eq_right dev, ite_eq_right dev]
    simp only [show (AccessType.AccessType_GPR == AccessType.AccessType_NV2) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- S3 backing holds at an intermediate memory call, even following descriptor
updates and completed stores elsewhere in the same instruction. -/
public theorem backed_at_call {W : Footprint} {s u : State} (h : ExecInvW W s u)
    (b : DataMemoryBacked s) : DataMemoryBacked u := by
  obtain ⟨_, _, _, _, cfg, inv⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 h).1).1
  constructor
  · intro va
    rw [cfg]
    exact b.cfg va
  · intro va c hc a hf
    exact takenInv_walkBacked b inv hc (cfg va) hf
  · intro va c hc a hf alt hm pa attrs ng gp ok
    rw [cfg] at hc
    obtain ⟨d, hd, eq⟩ := (takenInv_translate inv hc a).2 alt hm pa attrs ng gp ok
    obtain ⟨bound, ram⟩ := b.pageBacked va c hc a hf d hd pa attrs ng gp eq
    exact ⟨bound, fun i hi => ⟨takenInv_dom inv _ (ram i hi).1, (ram i hi).2⟩⟩
  · intro va c hc a hf hw alt hm pa attrs ng gp ok q c' hc' a' d hd
    rw [cfg] at hc hc'
    obtain ⟨x, hx, eq⟩ := (takenInv_translate inv hc a).2 alt hm pa attrs ng gp ok
    rw [(takenInv_translate inv hc' a').1] at hd
    exact b.tablesProtected va c hc a hf hw x hx pa attrs ng gp eq q c' hc' a' d hd
  · intro k
    have ctrl : Register.SCTLR_EL2.get u.regs = Register.SCTLR_EL2.get s.regs :=
      execInvW_entry_b64 h .SCTLR_EL2 (by rw [Exception.Iesb.entryReadLocs_eq]; simp)
    have eq := b.littleEndian k
    rw [endian s k, b.littleEndian] at eq
    rw [endian u k, execInvW_featureAt_eq h, ctrl, bigEndian_false_of_execInvW b h _ rfl]
    exact eq
end IsaWitness.Std.Leak
