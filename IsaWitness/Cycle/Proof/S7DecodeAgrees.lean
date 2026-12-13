/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S7Sound

/-! # Cycle (private): S7 decoder agreement.
`classify` returns a witnessed inventory form and the fields that encode the word (S7a,
`s7_classify_sound`). The form's step theorem then says that `__DecodeA64` on that word runs the
case program on those fields.

Ported verbatim from v10 `IsaWitness/Std/Cycle/Proof/S7Classify.lean` (D713), except:
- model names are spelled `Model.x` through `IsaWitness.ModelIface` (the signed statement opens
  the re-export namespace, which only a foundational module may do; C9);
- the pilot satisfiability witness (`s7_classify_decode_agrees_sat`, which imports the ADD
  pilot and with it S4/S5/S6) is not ported: D739 drops pilot sat witnesses in favour of the
  RefConfig.R1 witness. -/

open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **S7 decoder agreement.** A word classified as `d` decodes, under `__DecodeA64`, to exactly the
run of `d`'s case program on `d`'s fields, in any state user-ready for `d.form` that satisfies the
case's context. -/
theorem s7_classify_decode_agrees (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv)
    (h : classify inv w = some d) (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases)
    (real : Type) [Model.SailReal real] [Model.SailReal.Laws real] (pc : Int) (s : State)
    (hready : UserReady d.form s) (hctx : c.ctx.Holds s.regs) :
    (Model.__DecodeA64 (real := real) pc w : Model.SailM Unit) s =
      (c.prog real d.fields).run s := by
  have hw := IsaWitness.Std.Cycle.s7_classify_sound inv w d h
  subst hw
  have hstep := d.witness.step
  unfold FormSpec.Step at hstep
  split at hstep
  · exact hstep c hc real d.fields pc s hready hctx
  · exact hstep c hc real d.fields pc s hready hctx

/-- S7 decoder agreement as its signed statement. -/
theorem s7_classify_decode_agrees_holds : s7_classify_decode_agrees_stmt :=
  fun inv w d h c hc real _ _ pc s hready hctx =>
    s7_classify_decode_agrees inv w d h c hc real pc s hready hctx

end

end IsaWitness.Std.Cycle.Proof
