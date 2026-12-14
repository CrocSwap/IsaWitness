/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.PtrueData
import IsaWitness.Forms.Kit.Calls.Table
import IsaWitness.Forms.Kit.Writes.Table
import IsaWitness.Forms.Kit.Raises.Table
import IsaWitness.Forms.Kit.Choices.Table
import IsaWitness.Forms.Kit.Draws.Table

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


theorem vlCalls {ls : List CallKind} (p : Nat → Prog)
    (h : ∀ n, (p n).Calls ls) : (withVL p).Calls ls :=
  .test (Kit.Calls.Rules.lengthSetup true (.peek h))
    (Kit.Calls.Rules.lengthSetup false (.peek h))

theorem vlWrites {ls : List Loc} (p : Nat → Prog)
    (h : ∀ n, (p n).Writes ls) : (withVL p).Writes ls :=
  .test (Kit.Writes.Rules.lengthSetup true (.peek h))
    (Kit.Writes.Rules.lengthSetup false (.peek h))

theorem vlChoices {ls : List Nat} (p : Nat → Prog)
    (h : ∀ n, (p n).ChoiceSites ls) : (withVL p).ChoiceSites ls :=
  .test (Kit.Choices.Rules.lengthSetup true (.peek h))
    (Kit.Choices.Rules.lengthSetup false (.peek h))

theorem vlRaises {ls : List RaiseKind} (p : Nat → Prog)
    (h : ∀ n, (p n).Raises ls) : (withVL p).Raises ls :=
  .test (Kit.Raises.Rules.lengthSetup true (.peek h))
    (Kit.Raises.Rules.lengthSetup false (.peek h))

open IsaWitness.Forms.Impl in
theorem vlDraws (p : Nat → Prog)
    (h : ∀ n, (p n).DrawsSafe) : (withVL p).DrawsSafe :=
  ⟨Kit.Draws.Rules.lengthSetup true (p := .peek (fun r => (SimdLength.lengthAt r).toNat) p) h,
    Kit.Draws.Rules.lengthSetup false (p := .peek (fun r => (SimdLength.lengthAt r).toNat) p) h⟩

end IsaWitness.Forms.Impl.Forms.Sve

ck_rule IsaWitness.Forms.Impl.Forms.Sve.withVL IsaWitness.Forms.Impl.Forms.Sve.vlCalls
wk_rule IsaWitness.Forms.Impl.Forms.Sve.withVL IsaWitness.Forms.Impl.Forms.Sve.vlWrites
ch_rule IsaWitness.Forms.Impl.Forms.Sve.withVL IsaWitness.Forms.Impl.Forms.Sve.vlChoices
rk_rule IsaWitness.Forms.Impl.Forms.Sve.withVL IsaWitness.Forms.Impl.Forms.Sve.vlRaises
ds_rule IsaWitness.Forms.Impl.Forms.Sve.withVL IsaWitness.Forms.Impl.Forms.Sve.vlDraws
