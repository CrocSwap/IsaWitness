/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.ExclusiveMonitor
import IsaWitness.ModelIface.Arch.Memory.Defs.ExclusiveMonitor

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Local and global exclusive-monitor effects

The frozen model stores the set flag. Its address marks and local clear are pure unit
operations, while the STXR pass result draws at the local site and conditionally at the
global site. These rules expose the ordered effects without replacing those choices
with an architectural reservation predicate.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

set_option autoImplicit false

namespace IsaWitness.Std.Mem.ExclusiveMonitor

noncomputable section

theorem setExclusiveMonitors_run (address : BitVec 64) (size : Int) :
    AArch64_SetExclusiveMonitors address size = setMonitor address size := by
  simp only [AArch64_SetExclusiveMonitors, setMonitor, addressCheck,
    AArch64_MarkExclusiveVA, ite_self, bind_assoc]

theorem exclusiveMonitorsPass_run (address : BitVec 64) (size : Int) :
    AArch64_ExclusiveMonitorsPass address size = passMonitor address size := by
  simp only [AArch64_ExclusiveMonitorsPass, passMonitor, addressCheck, passAt,
    AArch64_IsExclusiveVA, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    IsExclusiveLocal, IsExclusiveGlobal, bind_assoc]

/-- The instruction's successful-store status is an independent one-bit draw. -/
theorem exclusiveMonitorsStatus_run :
    ExclusiveMonitorsStatus () =
      (do undefined_bitvector_at (← occLabel 2887) 1) := by
  rfl


/-- The oracle value supplied to the IM is the local draw, unless a shareable
local success requires the second, global draw. Only the executed sites advance. -/
theorem passAt_run (descriptor : AddressDescriptor) (s : State) :
    passAt descriptor s =
      let localPass := oracleChoiceSource.chooseAt .bool (nextLabel 1680 s) s.choiceState
      let afterLocal := bumpState 1680 s
      if localPass && (descriptor.memattrs.shareability != .Shareability_NSH) then
        .ok (oracleChoiceSource.chooseAt .bool (nextLabel 1679 afterLocal) afterLocal.choiceState)
          (bumpState 1679 afterLocal)
      else .ok localPass afterLocal := by
  simp only [passAt, ArmFull.occLabel, PreSail.undefined_bool_at, PreSail.chooseAt, bind,
      EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, occLabel_run,
    show ∀ k t, (bumpState k t).choiceState = t.choiceState from fun _ _ => rfl] <;> split <;> rfl

/-- A store that reaches its status call consumes only its separate one-bit draw. -/
theorem statusChoice_run (s : State) :
    ExclusiveMonitorsStatus () s =
      .ok (oracleChoiceSource.chooseAt (.bitvector 1) (nextLabel 2887 s) s.choiceState)
        (bumpState 2887 s) := rfl



end

end IsaWitness.Std.Mem.ExclusiveMonitor
