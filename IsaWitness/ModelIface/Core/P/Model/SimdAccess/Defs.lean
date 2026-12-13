/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.P.Model.Regime
public import IsaWitness.ModelIface.Core.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.P.Base.Draw

@[expose] public section

-- CORE: Normalizes the EL0 exception-routing queries into tests that preserve each model draw site.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.SimdAccess

noncomputable section






















def fullA64Plan (r : Regs) : Bool × List Nat :=
  if featureAt r .FEAT_SME_FA64 then
    if hostAt r || fullA64El1 r then
      (!(el2At r && !fullA64El2 r) && !(hasEL3 r && !fullA64El3 r), hostSites r ++ el2Sites r)
    else (false, hostSites r)
  else (false, [])







def PreservesRegs (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs



noncomputable def modelStreamingCondition : SailM Bool :=
  (( do
    if ((← do
         if ((← do
              (HaveSME ())) : Bool)
         then
           (do
             let w__1 ← (( do readReg Register.PSTATE ) : SailM ProcState )
             (pure (((w__1.SM == 1#1) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__3 ← (( do (IsFullA64Enabled ()) ) : SailM Bool )
        (pure (((! w__3) : Bool))))
    else (pure false) ) : SailM Bool )

noncomputable def modelStreamingGate : SailM Unit := do
  let w__4 ← modelStreamingCondition
  if (w__4 : Bool)
  then
    (do
      let w__5 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      (SMEAccessTrap .SMEExceptionType_Streaming w__5.EL))
  else (pure (()))



@[expose]
def ReadsRegs {α : Type} (ls : List Loc) (f : Regs → α) : Prop :=
  ∀ r r', Agree ls r r' → f r = f r'

variable {ls : List Loc}

end
end IsaWitness.Std.SimdAccess
