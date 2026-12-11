/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Writeback
public import IsaWitness.Std.Kit.EodCases

@[expose] public section

/-! # LOAD/STORE kit: the writeback-overlap decode choices

A pre-index or post-index decode with `n = t` and `n ≠ 31` draws a CONSTRAINED UNPREDICTABLE choice before the end of
decode: `Unpredictable_WBOVERLAPLD` (site 1208) for loads, `Unpredictable_WBOVERLAPST` (site 1209) for stores. The
programs here give that choice in `EodCases` form (`eodW bti` at each end-of-decode point): NOP (the end of decode,
then `EndOfInstruction`), UNDEF, UNKNOWN (load: the new base; store: the data) or the architected alternative
(load: no writeback; store: the register data). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- `EndOfInstruction` after the end of decode (Constraint_NOP). -/
def nopProg : Prog := .raise fun _ => .Error_ExceptionTaken ()

/-- Constraint_UNDEF. -/
def undefProg : Prog := .raise fun _ => .Error_Undefined ()

/-- The load writeback-overlap choice, when `overlap`; `k wb wbU`. -/
def wbOverlapLD (b overlap : Bool) (k : Bool → Bool → Prog) : Prog :=
  if overlap then
    .choose 1208 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b nopProg
      | 1 => EodCases.eodW b undefProg
      | 2 => EodCases.eodW b (k true true)
      | _ => EodCases.eodW b (k false false)
  else EodCases.eodW b (k true false)

/-- The store writeback-overlap choice, when `overlap`; `k rtU`. -/
def wbOverlapST (b overlap : Bool) (k : Bool → Prog) : Prog :=
  if overlap then
    .choose 1209 (.range 0 3) fun v =>
      match Sail.Int.toNatChecked v with
      | 0 => EodCases.eodW b (k false)
      | 1 => EodCases.eodW b nopProg
      | 2 => EodCases.eodW b undefProg
      | _ => EodCases.eodW b (k true)
  else EodCases.eodW b (k false)

/-- The constraint the load overlap pick returns for a drawn rank. -/
def rankLD (r : Nat) : Constraint :=
  if r == 0 then .Constraint_NOP else if r == 1 then .Constraint_UNDEF else if r == 2 then .Constraint_UNKNOWN
  else .Constraint_WBSUPPRESS

/-- The constraint the store overlap pick returns for a drawn rank. -/
def rankST (r : Nat) : Constraint :=
  if r == 0 then .Constraint_NONE else if r == 1 then .Constraint_NOP else if r == 2 then .Constraint_UNDEF
  else .Constraint_UNKNOWN

/-- A load decode with writeback, from the overlap check on: the choice, the end of decode and the execute
`m wback wb_unknown`. `c0` is the decode's earlier (unused) constraint draw and `msg` the model's assertion text. -/
def wbDecodeLD (c0 : Constraint) (overlap : Bool) (msg : String) (m : Bool → Bool → SailM Unit) : SailM Unit := do
  let wb_unknown : Bool := false
  let wback : Bool := true
  let (_c, wb_unknown, wback) ← (( do
    if overlap then
      (do
        let w__0 ← (( do (ConstrainUnpredictable .Unpredictable_WBOVERLAPLD) ) : SailM Constraint )
        let c := (w__0 : Constraint)
        ArmFull.assert ((BEq.beq c Constraint.Constraint_WBSUPPRESS) || ((BEq.beq c Constraint.Constraint_UNKNOWN) ||
          ((BEq.beq c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
        let (wb_unknown, wback) ← (( do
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
          | _ => (pure ((wb_unknown, wback))) ) : SailM (Bool × Bool) )
        (pure ((c, wb_unknown, wback))))
    else (pure ((c0, wb_unknown, wback))) ) : SailM (Constraint × Bool × Bool) )
  (__ArmCertEndOfDecode ())
  m wback wb_unknown

/-- A store decode with writeback, from the overlap check on: the choice, the end of decode and the execute
`m rt_unknown`. -/
def wbDecodeST (overlap : Bool) (msg : String) (m : Bool → SailM Unit) : SailM Unit := do
  let rt_unknown ← (( do
    if overlap then
      (do
        let c ← ConstrainUnpredictable .Unpredictable_WBOVERLAPST
        ArmFull.assert ((BEq.beq c Constraint.Constraint_NONE) || ((BEq.beq c Constraint.Constraint_UNKNOWN) || ((BEq.beq
                c Constraint.Constraint_UNDEF) || (BEq.beq c Constraint.Constraint_NOP)))) msg
        match c with
        | .Constraint_NONE => pure false
        | .Constraint_UNKNOWN => pure true
        | .Constraint_UNDEF =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((.Error_Undefined ())))
        | .Constraint_NOP =>
          (do
            (__ArmCertEndOfDecode ())
            (EndOfInstruction ())
            (pure false))
        | _ => pure false)
    else pure false ) : SailM Bool )
  (__ArmCertEndOfDecode ())
  m rt_unknown

end
end IsaWitness.Std.LdstKit
