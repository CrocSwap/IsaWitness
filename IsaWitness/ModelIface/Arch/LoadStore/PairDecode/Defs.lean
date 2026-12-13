/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.LoadStore.Pair

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: the pair decode choices

A pair load decode draws up to two CONSTRAINED UNPREDICTABLE choices before the end of decode: the
writeback
overlap `Unpredictable_WBOVERLAPLD` (site 1208; pre/post-index with `n = t` or `n = t2`, `n ≠ 31`),
then the
register overlap `Unpredictable_LDPOVERLAP` (site 1197; `t = t2`): NOP, UNDEF or UNKNOWN data. A
pair store has the
store overlap choice only (`wbDecodeST`, site 1209). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

omit hMF in
/-- The register-overlap choice (when `overlap`), then the end of decode; `k rtU`. -/
@[expose]
def ldpOverlap (b overlap : Bool) (k : Bool → Prog) : Prog :=
  if overlap then
    .choose 1197 (.range 0 2) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | _ => EodCases.eodW b (k true)
  else EodCases.eodW b (k false)

omit hMF in
/-- A pair load decode: the writeback-overlap choice (when `ovWB`; `wb0` the form's writeback), then
`ldpOverlap`; `k rtU wbU wb`. -/
@[expose]
def pairOverlapLD (b ovWB ovLDP wb0 : Bool) (k : Bool → Bool → Bool → Prog) : Prog :=
  if ovWB then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | 2 => ldpOverlap b ovLDP fun rtU => k rtU true wb0
      | _ => ldpOverlap b ovLDP fun rtU => k rtU false false
  else ldpOverlap b ovLDP fun rtU => k rtU false wb0

/-! ## The decode's overlap blocks, as the model writes them -/

omit hMF in
/-- The constraint the register-overlap pick returns for a drawn rank. -/
def rankLDP (r : Nat) : Constraint :=
  if r == 0 then .Constraint_NOP else if r == 1 then .Constraint_UNDEF else .Constraint_UNKNOWN

omit hMF in
/-- The writeback-overlap block of a pair load (model text); `(wb_unknown, wback)`. -/
@[expose]
def wbldBlock (ovWB wb0 : Bool) (msg : String) : SailM (Bool × Bool) := do
  let wb_unknown : Bool := false
  let wback : Bool := wb0
  if ovWB then
    (do
      let c ← (( do (ConstrainUnpredictable .Unpredictable_WBOVERLAPLD) ) : SailM Constraint)
      ArmFull.assert ((BEq.beq c Constraint.Constraint_WBSUPPRESS) || ((BEq.beq c
          Constraint.Constraint_UNKNOWN) ||
        ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
      match c with
      | .Constraint_WBSUPPRESS =>
        (let wback : Bool := false
        (pure ((wb_unknown, wback))))
      | .Constraint_UNKNOWN =>
        (let wb_unknown : Bool := true
        (pure ((wb_unknown, wback))))
      | .Constraint_UNDEF =>
        (do
          (__ArmCertEndOfDecode ())
          sailThrow ((.Error_Undefined ())))
      | .Constraint_NOP =>
        (do
          (__ArmCertEndOfDecode ())
          (EndOfInstruction ())
          (pure ((wb_unknown, wback))))
      | _ => (pure ((wb_unknown, wback))))
  else (pure ((wb_unknown, wback)))

omit hMF in
/-- The register-overlap block of a pair load (model text); `rt_unknown`. -/
@[expose]
def ldpBlock (ovLDP : Bool) (msg : String) : SailM Bool := do
  let rt_unknown : Bool := false
  if ovLDP then
    (do
      let c ← (( do (ConstrainUnpredictable .Unpredictable_LDPOVERLAP) ) : SailM Constraint )
      ArmFull.assert ((BEq.beq c Constraint.Constraint_UNKNOWN) || ((BEq.beq c
          Constraint.Constraint_UNDEF) ||
        (BEq.beq c Constraint.Constraint_NOP))) msg
      match c with
      | .Constraint_UNKNOWN => (pure (true))
      | .Constraint_UNDEF =>
        (do
          (__ArmCertEndOfDecode ())
          sailThrow ((.Error_Undefined ())))
      | .Constraint_NOP =>
        (do
          (__ArmCertEndOfDecode ())
          (EndOfInstruction ())
          (pure (rt_unknown)))
      | _ => (pure (rt_unknown)))
  else (pure (rt_unknown))

omit hMF in
/-- A pair load decode from the overlap checks on: the two blocks, the datasize assertion, the end
of decode and
the execute `m rt_unknown wb_unknown wback`. -/
@[expose]
def pairDecodeLD (ovWB ovLDP wb0 : Bool) (msg1 msg3 msg4 : String) (dsOk : Bool)
    (m : Bool → Bool → Bool → SailM Unit) : SailM Unit := do
  let (wb_unknown, wback) ← wbldBlock ovWB wb0 msg1
  let rt_unknown ← ldpBlock ovLDP msg3
  ArmFull.assert dsOk msg4
  (__ArmCertEndOfDecode ())
  m rt_unknown wb_unknown wback

/-! ## Effects of a pair `EodCases` specification -/

namespace PairEffects

variable {F : Type}

omit hMF in
/-- The `FormEffects` of an `EodCases` specification whose decode programs satisfy `PFx`. It may
  raise. -/
@[expose]
noncomputable def effects {f : Form} (D : Bool → F → Prog) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) (enc : F → BitVec 32) {em ei eo hidx hfl}
    (hfx : ∀ b x, PFx (D b x)) :
    FormEffects (EodCases.spec (f := f) D ks ls hD enc em ei eo hidx hfl) where
  writes := .bInt .SEE :: ldstWrites
  writes_ok := by
    intro c hc real _ x
    have hx := fun b =>
        writes_mono (fun l hl => List.mem_cons_of_mem (Loc.bInt .SEE) hl) (hfx b x).w
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (see_in _) (bumps_writes ks (hx false))
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (see_in _) (bumps_writes ks (hx true))
    cases hc
  calls := gprPairCalls
  calls_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_calls ks (hfx false x).c)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_calls ks (hfx true x).c)
    cases hc
  choices := gprPairChoices
  choices_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_choices ks (hfx false x).k)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (bumps_choices ks (hfx true x).k)
    cases hc
  raises := true
  raises_ok := fun h => by cases h
  raiseKinds_ok := by intros; exact Prog.raises_all _
  invisible_sub := by simp

end PairEffects

end
end IsaWitness.Std.LdstKit
