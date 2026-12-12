/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryArms
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacHintRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacHintRetry

/-!
# Arm (c) of `PartSeeRetryV2` (decision 241): the AUTIA/AUTIB selector words

`AUTIA` (SEE 63) and `AUTIB` (SEE 65) raise `Error_See` on the selector words `0xD50321BF` and `0xD50321FF`. The
re-decode reaches the HINT clause (SEE 104), in one of its reserved cubes: the clause draws its hint operation
(site 4018), runs end-of-decode and ends the instruction (`PacHintRetry.autiaAlias_dispatch`,
`PacHintRetry.hintUnallocated`). Neither word has a form above its raiser (`classifyFormAbove` is `none`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.Cycle.Proof.SeeRetryAut
set_option autoImplicit false

public section

/-- The draw counters commute with a register-file update. -/
theorem bumpsState_withRegs (ks : List Nat) (s : State) (r : Regs) :
    BtiStep.bumpsState ks { s with regs := r } = { BtiStep.bumpsState ks s with regs := r } := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem seeSet_twice (r : Regs) (old next : Int) :
    Register.SEE.set next (Register.SEE.set old r) = Register.SEE.set next r := by
  simp only [Register.SEE, Regs.ref_Int_set, RegMap.set_set_same]

private theorem seeSet_pc (r : Regs) (k : Int) : (Register.SEE.set k r)._PC = r._PC := rfl

/-- **Arm (c), AUTIA.** From the raise state at SEE 63, the retried decode of `0xD50321BF` is the unallocated hint. -/
theorem armC_autia (real : Type) [SailReal real] (sX : State) (ks : List Nat) :
    (__DecodeA64 (real := real)
        (BitVec.toNat (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }).regs._PC)
        0xD50321BF#32 : SailM Unit) (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }) =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
        (BtiStep.bumpsState [4018]
          { (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }) with
            regs := Register.SEE.set 104
              (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 63 sX.regs }).regs }) := by
  rw [bumpsState_withRegs, ← BtiStep.bumpsState_regs ks sX]
  generalize BtiStep.bumpsState ks sX = t
  have hd := autiaAlias_dispatch (real := real) t
  simp only [seeSet_pc, seeSet_twice]
  rw [hd]
  exact hintUnallocated 5#3 _ (Or.inl rfl)

/-- **Arm (c), AUTIB.** From the raise state at SEE 65, the retried decode of `0xD50321FF` is the unallocated hint. -/
theorem armC_autib (real : Type) [SailReal real] (sX : State) (ks : List Nat) :
    (__DecodeA64 (real := real)
        (BitVec.toNat (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }).regs._PC)
        0xD50321FF#32 : SailM Unit) (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }) =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
        (BtiStep.bumpsState [4018]
          { (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }) with
            regs := Register.SEE.set 104
              (BtiStep.bumpsState ks { sX with regs := Register.SEE.set 65 sX.regs }).regs }) := by
  rw [bumpsState_withRegs, ← BtiStep.bumpsState_regs ks sX]
  generalize BtiStep.bumpsState ks sX = t
  have hd := autibAlias_dispatch (real := real) t
  simp only [seeSet_pc, seeSet_twice]
  rw [hd]
  exact hintUnallocated 7#3 _ (Or.inr rfl)

/-- Neither selector word has a decode clause above its raiser. -/
theorem autia_above_none : classifyFormAbove 63 0xD50321BF#32 = none :=
  SeeAboveCert.classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50321BF#32) (by decide) (by decide +kernel)

theorem autib_above_none : classifyFormAbove 65 0xD50321FF#32 = none :=
  SeeAboveCert.classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50321FF#32) (by decide) (by decide +kernel)

end

end IsaWitness.Std.Cycle.Proof.SeeRetryAut
