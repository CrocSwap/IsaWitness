/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.SeeRetryDecode
public import IsaWitness.ModelIface.Step.Cycle.Internal.SeeRetryMem
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch

public noncomputable section

/-! (D1009) Decode-retry and `SEE`-frame proofs for `s3_partSeeRetryV2_proved`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.SeeRetryDecode

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

private theorem see63 (r : Regs) : Register.SEE.get (Register.SEE.set 63 r) = 63 := rfl
private theorem see65 (r : Regs) : Register.SEE.get (Register.SEE.set 65 r) = 65 := rfl

private theorem seeOverwrite (r : Regs) (old next : Int) :
    Register.SEE.set next (Register.SEE.set old r) = Register.SEE.set next r := by
  simp only [Register.SEE, Regs.ref_Int_set, RegMap.set_set_same]

private theorem autiaHintSlices :
    (0xd50321bf#32 : BitVec 32).extractLsb' 5 3 = 5#3 ∧
      (0xd50321bf#32 : BitVec 32).extractLsb' 8 4 = 1#4 := by decide

private theorem autibHintSlices :
    (0xd50321ff#32 : BitVec 32).extractLsb' 5 3 = 7#3 ∧
      (0xd50321ff#32 : BitVec 32).extractLsb' 8 4 = 1#4 := by decide

private theorem hintUnallocated (op : BitVec 3) (s : State)
    (other : op = 5#3 ∨ op = 7#3) :
    decode_hint_aarch64_instrs_system_hints op 1#4 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ()) (bumpState 4018 s) := by
  have hocc : (PreSail.occLabel 4018 : SailM ChoiceLabel) s =
      .ok (nextLabel 4018 s) (bumpState 4018 s) := rfl
  obtain ⟨value, picked⟩ : ∃ v, undefined_SystemHintOp (nextLabel 4018 s) () (bumpState 4018 s) =
      .ok v (bumpState 4018 s) := ⟨_, rfl⟩
  rcases other with rfl | rfl <;>
    simp (config := {decide := true}) only [decode_hint_aarch64_instrs_system_hints,
      ArmFull.occLabel, occLabel, hocc, picked, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
      Sail.BitVec.slice, BitVec.extractLsb, BitVec.setWidth_eq, Nat.reduceSub, Nat.reduceAdd,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, EndOfInstruction,
      sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
      pure, EStateM.pure]
  all_goals cases __ArmCertEndOfDecode () (bumpState 4018 s) <;> rfl

local macro "unallocated_hint_dispatch" : tactic =>
  `(tactic| (
    rw [__DecodeA64]
    simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
      Sail.BitVec.slice, BitVec.extractLsb, BitVec.reduceBEq,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rw [__DecodeA64_BranchExcSys]
    simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
      Sail.BitVec.slice, Sail.BitVec.access, Sail.BitVec.join1, BitVec.extractLsb,
      BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure,
      EStateM.pure, pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply,
      see63, see65, seeOverwrite, autiaHintSlices.1, autiaHintSlices.2, autibHintSlices.1,
      autibHintSlices.2]
    all_goals try rfl))

private theorem armC_autia_pf {real : Type} [Sail.SailReal real] (t : State) :
    (__DecodeA64 (real := real) t.regs._PC.toNat 0xD50321BF#32 : SailM Unit)
      { t with regs := Register.SEE.set 63 t.regs } =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
      (BtiStep.bumpsState [4018] { t with regs := Register.SEE.set 104 t.regs }) := by
  have hd : (__DecodeA64 (real := real) t.regs._PC.toNat 0xD50321BF#32 : SailM Unit)
      { t with regs := Register.SEE.set 63 t.regs } =
      decode_hint_aarch64_instrs_system_hints 5#3 1#4
        { t with regs := Register.SEE.set 104 t.regs } := by
    unallocated_hint_dispatch
  rw [hd]
  exact hintUnallocated 5#3 _ (Or.inl rfl)

private theorem armC_autib_pf {real : Type} [Sail.SailReal real] (t : State) :
    (__DecodeA64 (real := real) t.regs._PC.toNat 0xD50321FF#32 : SailM Unit)
      { t with regs := Register.SEE.set 65 t.regs } =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
      (BtiStep.bumpsState [4018] { t with regs := Register.SEE.set 104 t.regs }) := by
  have hd : (__DecodeA64 (real := real) t.regs._PC.toNat 0xD50321FF#32 : SailM Unit)
      { t with regs := Register.SEE.set 65 t.regs } =
      decode_hint_aarch64_instrs_system_hints 7#3 1#4
        { t with regs := Register.SEE.set 104 t.regs } := by
    unallocated_hint_dispatch
  rw [hd]
  exact hintUnallocated 7#3 _ (Or.inr rfl)

local macro "eval_decode_bes " hsee:term : tactic => `(tactic| (
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
    Nat.reduceAdd, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
    Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    pure, EStateM.pure, pure_bind, EStateM.bind, bind, PreSail.readReg_apply,
    PreSail.writeReg_apply, $hsee:term]
  try rfl))

private theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 9, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl)))))))))
  | 10, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl))))))))))
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | 13, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | 14, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | 15, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
  | _ + 16, h => exfalso; omega

private theorem retry_msr_unalloc_pf {real : Type} [Sail.SailReal real] (pc : Int) (t : State)
    (op2 : BitVec 3) (crm : BitVec 4)
    (hop2 : op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3)
    (hne : ¬ (op2 = 1#3 ∧ crm = 0#4))
    (hsee : Register.SEE.get t.regs = 703) :
    (__DecodeA64 (real := real) pc (msrImmWord crm op2) : SailM Unit) t =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) t := by
  unfold msrImmWord
  rcases hop2 with rfl | rfl | rfl <;>
  · rcases bv4_cases crm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd ⟨rfl, rfl⟩ hne
      | (eval_decode_bes hsee)

theorem facts_pf : Facts where
  armC_autia_decode := fun {_} _ t => armC_autia_pf t
  armC_autib_decode := fun {_} _ t => armC_autib_pf t
  retry_msr_unalloc := fun {_} _ pc t op2 crm hop2 hne hsee =>
    retry_msr_unalloc_pf pc t op2 crm hop2 hne hsee
  memPremises_seeSet := IsaWitness.ModelIface.Step.SeeRetryMem.memPremises_seeSet_pf

end IsaWitness.ModelIface.Step.SeeRetryDecode
