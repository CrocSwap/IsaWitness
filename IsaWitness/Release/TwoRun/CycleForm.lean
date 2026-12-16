/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle
public import IsaWitness.Release.TwoRun.CycleFrame

/-!
# `Release.TwoRun.CycleForm`: the decode body from the per-form rules (C6 b2.2)

`decodeBody w` (`__DecodeA64` at the current `_PC`) pairs when `_PC` is public (both runs decode
at the same address) and the word's decode pairs at that address: `decodeBody_spair`.
`decodeBody_spair_of_form`: the premise in the shape the per-form decoder rules give it
(`sdecode_pair` and its instances: a pair of `UserReady` states at a fixed `pc`), with the state
invariant giving `UserReady` and the word encoding the form's fields. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]

theorem decodeBody_run (w : BitVec 32) (s : State) :
    (decodeBody (real := real) w) s = (__DecodeA64 (real := real) s.regs._PC.toNat w) s := rfl

variable [A : IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]

/-- The decode body pairs at a public `_PC` when the word's decode pairs there. -/
theorem decodeBody_spair {S Se S' : SLab} (w : BitVec 32) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hw : ∀ s s', SLow S s s' → SPairAt er Se S' (fun _ _ => True)
      (__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit)
      (__DecodeA64 (real := real) s.regs._PC.toNat w) s s') :
    SPairM er S Se S' Eq (decodeBody (real := real) w) (decodeBody (real := real) w) := by
  intro s s' hs
  have hpcEq : s'.regs._PC = s.regs._PC := (A.agree_PC hs.1.regs hpc).symm
  have h := hw s s' hs
  unfold SPairAt at h ⊢
  rw [decodeBody_run, decodeBody_run, hpcEq]
  exact SResRel.mono (SLab.Le.refl _) (SLab.Le.refl _) (fun a b _ => Subsingleton.elim a b) h

/-- The same from a per-form decoder rule: every `SLow S` state is `UserReady` for the form, and
the word is the form's encoding of `x`. -/
theorem decodeBody_spair_of_form {S Se S' : SLab} {form : Form} {Fields : Type}
    (encode : Fields → BitVec 32) (x : Fields) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hready : ∀ s, S.sinv s → UserReady form s)
    (hrule : ∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow S s s' → SPairAt er Se S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') :
    SPairM er S Se S' Eq (decodeBody (real := real) (encode x))
      (decodeBody (real := real) (encode x)) :=
  decodeBody_spair _ hpc fun s s' hs =>
    hrule _ s s' (hready s hs.2.1) (hready s' hs.2.2) hs

end IsaWitness.Release.TwoRun
