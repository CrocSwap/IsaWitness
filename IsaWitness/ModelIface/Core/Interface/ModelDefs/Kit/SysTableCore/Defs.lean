/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Core.Interface.ModelGen
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.SysTableCore.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.SysTable
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- The fixed-selector read wrapper after its selector-specific prechecks have reduced. -/
def rawRead (t : BitVec 5) (body : BitVec 2 → SailM Unit) (tail : SailME Unit Unit) : SailM Unit :=
  SailME.run do
    let _ ← ((do undefined_int_at (← occLabel 2895) ()) : SailME Unit Int)
    let _ ← ((do undefined_int_at (← occLabel 2896) ()) : SailME Unit Int)
    let _ ← (X_read t.toNat 64 : SailM (BitVec 64))
    let pst ← readReg Register.PSTATE
    body pst.EL
    tail

/-- The fixed-selector write wrapper for rows that leave the source GPR unchanged before the
  register handler. -/
def rawWrite (t : BitVec 5) (body : BitVec 2 → SailM Unit) : SailM Unit :=
  SailME.run do
    let _ ← ((do undefined_int_at (← occLabel 2897) ()) : SailME Unit Int)
    let v ← (X_read t.toNat 64 : SailM (BitVec 64))
    let _ ← PMUCounterMask ()
    let tmp ← ((do undefined_bitvector_at (← occLabel 2898) 64) : SailME Unit (BitVec 64))
    let _ ← ((do undefined_bool_at (← occLabel 2899) ()) : SailME Unit Bool)
    let v' ← (X_read t.toNat 64 : SailM (BitVec 64))
    let (restore, before) ← (if v != v' then
      (do
        let v₀ ← X_read t.toNat 64
        X_set t.toNat 64 v
        pure (true, v₀)) else pure (false, tmp) : SailME Unit (Bool × BitVec 64))
    let pst ← readReg Register.PSTATE
    body pst.EL
    if restore then (do X_set t.toNat 64 before; pure ()) else pure ()

/-- NZCV, TPIDR and FP selectors leave the CurrentEL-specific post-read adjustment inactive in EL0.
  -/
def currentELTail (op0 op1 n m op2 : Int) (t : BitVec 5) : SailME Unit Unit := do
  let nv ← AArch64_CheckNVCondsIfCurrentEL op0 op1 n m op2
  if nv then
    (do
      (do
        let x ← X_read t.toNat 64
        X_set t.toNat 64 (BitVec.updateSubrange x 3 2 2#2) : SailME Unit Unit)
      pure ())
  else pure ()

/-- The DCZID read handler returns the register; the wrapper derives DZP from the active regime's
  controls. -/
def dczidTail (t : BitVec 5) : SailME Unit Unit := do
  let p ← readReg Register.PSTATE
  if p.EL == EL0 then
    (do
      let host ← IsInHost ()
      if host then
        (do
          let x ← X_read t.toNat 64
          let sctlr ← readReg Register.SCTLR_EL2
          let dzp := if _get_SCTLR_EL2_Type_DZE sctlr == 0#1 then 1#1 else 0#1
          X_set t.toNat 64 (Sail.BitVec.updateSubrange x 4 4 dzp))
      else
        (do
          let x ← X_read t.toNat 64
          let prohibited ←
            (do
              let sctlr ← readReg Register.SCTLR_EL1
              if _get_SCTLR_EL1_Type_DZE sctlr == 0#1 then
                pure true
              else
                if (← EL2Enabled ()) then
                  (do let hcr ← readReg Register.HCR_EL2; pure (_get_HCR_EL2_Type_TDZ hcr == 1#1))
                else pure false)
          let dzp := if prohibited then 1#1 else 0#1
          X_set t.toNat 64 (Sail.BitVec.updateSubrange x 4 4 dzp)))
  else
    (do
      let p ← readReg Register.PSTATE
      if p.EL == EL1 then
        (do
          let x ← X_read t.toNat 64
          let prohibited ←
            (do
              if (← EL2Enabled ()) then
                (do let hcr ← readReg Register.HCR_EL2; pure (_get_HCR_EL2_Type_TDZ hcr == 1#1))
              else pure false)
          let dzp := if prohibited then 1#1 else 0#1
          X_set t.toNat 64 (Sail.BitVec.updateSubrange x 4 4 dzp))
      else pure ())

end IsaWitness.Std.SysTable
