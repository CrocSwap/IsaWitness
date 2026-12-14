/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Decode.Interface.NonInventory

@[expose] public noncomputable section

/-! # Cycle.S7: foundational (statements only; text verbatim from the signed-statement reference
set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Defs.lean
namespace IsaWitness.Std.Cycle
open IsaWitness.Std
open IsaWitness.ModelIface.Model

/-- **S7a (`classify_sound`)** — proved directly from `FormSpec.encode_onto`. -/
def s7_classify_sound_stmt : Prop :=
  ∀ (inv : InventoryWitnesses) (w : BitVec 32)
    (d : DecodedForm inv) (h : classify inv w = some d),
    d.witness.spec.encode d.fields = w

end IsaWitness.Std.Cycle

-- source: IsaWitness/Std/Cycle/Proof/S7Complete.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std

/-- **S7b (`classify_complete`, signed amendment B').** Every encoding of a witnessed inventory form
that avoids the form's reserved cubes classifies, under an inventory that witnesses every form
outside `Std.Cycle.excludedForms`. -/
def s7_classify_complete_stmt : Prop :=
  ∀ (inv : InventoryWitnesses)
    (f : Form) (W : FormWitness f) (hinv : inv f = some W) (x : W.spec.Fields)
    (htot : ∀ g, g ∉ Std.Cycle.excludedForms → (inv g).isSome)
    (hres : ∀ c ∈ f.reserved, W.spec.encode x &&& c.1 ≠ c.2),
    ∃ d : DecodedForm inv, classify inv (W.spec.encode x) = some d

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S7Classify.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model

/-- **S7 decoder agreement.** A word classified as `d` decodes, under `__DecodeA64`, to exactly the
run of `d`'s case program on `d`'s fields, in any state user-ready for `d.form` that satisfies
the case's context. -/
def s7_classify_decode_agrees_stmt : Prop :=
  ∀ (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv)
    (h : classify inv w = some d) (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases)
    (real : Type) [SailReal real] [SailReal.Laws real] (pc : Int) (s : State)
    (hready : UserReady d.form s) (hctx : c.ctx.Holds s.regs),
    (__DecodeA64 (real := real) pc w : SailM Unit) s = (c.prog real d.fields).run s

end IsaWitness.Std.Cycle.Proof

-- source: new-card/SignedProps.lean (l4-fidelity thin draft)
namespace IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- **S7c (Optional decoder coverage).** Any 32-bit word outside the inventory (`classifyForm w =
none`) and outside every non-inventory decode root whose decode guard can pass in `s`
(`OutsideInventoryEnabled s.regs w = false`, `Std/Cycle/NonInventory`, generated) causes Sail's
A64 decoder `__DecodeA64` to raise an unallocated/undefined/SEE exception (which
`__InstructionExecute` converts to `AArch64_UndefinedFault ()`, giving S3 branch (b)
`.undefined`). Amended by Doug 2026-12-09 (option A, `hscope`): without it the statement is
false, e.g. BFCVTN on a state with FEAT_BF16 decodes and executes. -/
def s7_decoder_coverage_stmt [IsaWitness.Std.Cycle.NonInventoryData] : Prop :=
  ∀ (w : BitVec 32)
    (hnone : classifyForm w = none)
    (real : Type) [SailReal real] (pc : Int) (s : State) (hready : UserReadyCycle s)
    -- S7c amended by Doug 2026-12-09 (option A): the word is outside every enabled non-inventory
    -- decode root.
    (hscope : OutsideInventoryEnabled s.regs w = false),
    (∃ (e : ArmFull.exception) (t : State),
      (__DecodeA64 (real := real) pc w : SailM Unit) s = .error (.User e) t ∧
      (IsUNDEFINED e || IsUNPREDICTABLE e || IsSEE e) = true) ∨
    -- Amended by Doug 2026-12-13 (D804, option B): with a pending branch-target fault, end of
    -- decode raises the branch-target exception. `u` differs from `s` only in choice counters and
    -- (amendment C) the `SEE` latch, which the decoder writes before it runs the selected clause.
    (btiFault s = true ∧ ∃ u : State,
      u = { s with regs := Register.SEE.set (Register.SEE.get u.regs) s.regs,
                   choiceOcc := u.choiceOcc } ∧
      (__DecodeA64 (real := real) pc w : SailM Unit) s = bteAt u)

end IsaWitness.Std.Cycle
