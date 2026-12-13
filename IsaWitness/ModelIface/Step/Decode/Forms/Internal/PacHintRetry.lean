/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.Retry
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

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
  obtain ⟨value, picked⟩ : ∃ v, undefined_SystemHintOp (nextLabel 4018 s) () (bumpState 4018 s) =
      .ok v (bumpState 4018 s) := ⟨_, rfl⟩
  rcases other with rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_hint_aarch64_instrs_system_hints, ArmFull.occLabel,
      occLabel_run, picked, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, Sail.BitVec.slice,
          BitVec.extractLsb,
      BitVec.setWidth_eq, Nat.reduceSub, Nat.reduceAdd, BitVec.reduceBEq, Bool.false_eq_true,
          ↓reduceIte,
      bind, EStateM.bind, EndOfInstruction, sailThrow, PreSail.sailThrow, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw]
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
          EStateM.pure,
      pure_bind, EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, see63, see65,
          seeOverwrite,
      autiaHintSlices.1, autiaHintSlices.2, autibHintSlices.1, autibHintSlices.2]
    all_goals try rfl))

private theorem autiaAlias_dispatch {real : Type} [SailReal real] (s : State) :
    __DecodeA64 (real := real) s.regs._PC.toNat 0xd50321bf#32
      {s with regs := Register.SEE.set 63 s.regs} =
    decode_hint_aarch64_instrs_system_hints 5#3 1#4
      {s with regs := Register.SEE.set 104 s.regs} := by
  unallocated_hint_dispatch

private theorem autibAlias_dispatch {real : Type} [SailReal real] (s : State) :
    __DecodeA64 (real := real) s.regs._PC.toNat 0xd50321ff#32
      {s with regs := Register.SEE.set 65 s.regs} =
    decode_hint_aarch64_instrs_system_hints 7#3 1#4
      {s with regs := Register.SEE.set 104 s.regs} := by
  unallocated_hint_dispatch

/-- The unused AUTIA selector retries the actual HINT decoder at the live
retry latch, runs end-of-decode, and ends the instruction if BTI permits it. -/
theorem autiaAlias_exact {real : Type} [SailReal real] (s : State)
    (ready : UserReady Autia.form s) (off : Debug.Off s) :
    (__DecodeExecute (real := real) .__A64 (Autia.encode ⟨0#1,1#1⟩)) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
          (BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}) :=
              by
  let retry : State := {s with regs := Register.SEE.set 63 s.regs}
  have raw := Autia.decode_eq (featureAt s.regs .FEAT_BTI) real ⟨0#1,1#1⟩ s.regs._PC.toNat s ready
      rfl
  have see : __DecodeA64 (real := real) s.regs._PC.toNat (Autia.encode ⟨0#1,1#1⟩) s =
      .error (.User (.Error_See "HINT")) retry := raw
  rw [decodeExecute_eq_of_see _ s retry off "HINT" see]
  rw [executeA64_whenNotHalted _ _ (show haltedAt retry.regs = false from
                                    (show haltedAt s.regs = false from haltedAt_of_off off))]
  have source : __DecodeA64 (real := real) retry.regs._PC.toNat (Autia.encode ⟨0#1,1#1⟩) retry =
      decode_hint_aarch64_instrs_system_hints 5#3 1#4
        {s with regs := Register.SEE.set 104 s.regs} := autiaAlias_dispatch s
  rw [source]
  exact hintUnallocated 5#3 _ (Or.inl rfl)

/-- The unused AUTIB selector follows the same HINT continuation from its
own source SEE index. -/
theorem autibAlias_exact {real : Type} [SailReal real] (s : State)
    (ready : UserReady Autib.form s) (off : Debug.Off s) :
    (__DecodeExecute (real := real) .__A64 (Autib.encode ⟨0#1,1#1⟩)) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
          (BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}) :=
              by
  let retry : State := {s with regs := Register.SEE.set 65 s.regs}
  have raw := Autib.decode_eq (featureAt s.regs .FEAT_BTI) real ⟨0#1,1#1⟩ s.regs._PC.toNat s ready
      rfl
  have see : __DecodeA64 (real := real) s.regs._PC.toNat (Autib.encode ⟨0#1,1#1⟩) s =
      .error (.User (.Error_See "HINT")) retry := raw
  rw [decodeExecute_eq_of_see _ s retry off "HINT" see]
  rw [executeA64_whenNotHalted _ _ (show haltedAt retry.regs = false from
                                    (show haltedAt s.regs = false from haltedAt_of_off off))]
  have source : __DecodeA64 (real := real) retry.regs._PC.toNat (Autib.encode ⟨0#1,1#1⟩) retry =
      decode_hint_aarch64_instrs_system_hints 7#3 1#4
        {s with regs := Register.SEE.set 104 s.regs} := autibAlias_dispatch s
  rw [source]
  exact hintUnallocated 7#3 _ (Or.inr rfl)

end IsaWitness.Std.UserView.Decode
end
