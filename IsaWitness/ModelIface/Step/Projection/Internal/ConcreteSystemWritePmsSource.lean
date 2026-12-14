/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 550000
set_option Elab.async false
set_option maxRecDepth 24000
set_option autoImplicit false
public section

def eventFilterPart0 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__0 ← (( do
    (__IMPDEF_boolean "event 63 is not implemented, or filtering on event 63 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__0) : Bool)
    then
      (do
        let w__1 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 63 63 (_get_PMSNEVFR_EL1_Type_E63 w__1)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__2 ← (( do
    (__IMPDEF_boolean "event 62 is not implemented, or filtering on event 62 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__2) : Bool)
    then
      (do
        let w__3 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 62 62 (_get_PMSNEVFR_EL1_Type_E62 w__3)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__4 ← (( do
    (__IMPDEF_boolean "event 61 is not implemented, or filtering on event 61 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__4) : Bool)
    then
      (do
        let w__5 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 61 61 (_get_PMSNEVFR_EL1_Type_E61 w__5)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__6 ← (( do
    (__IMPDEF_boolean "event 60 is not implemented, or filtering on event 60 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__6) : Bool)
    then
      (do
        let w__7 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 60 60 (_get_PMSNEVFR_EL1_Type_E60 w__7)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart0_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart0 r tail = (do
  let w__0 ← (( do
    (__IMPDEF_boolean "event 63 is not implemented, or filtering on event 63 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__0) : Bool)
    then
      (do
        let w__1 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 63 63 (_get_PMSNEVFR_EL1_Type_E63 w__1)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__2 ← (( do
    (__IMPDEF_boolean "event 62 is not implemented, or filtering on event 62 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__2) : Bool)
    then
      (do
        let w__3 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 62 62 (_get_PMSNEVFR_EL1_Type_E62 w__3)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__4 ← (( do
    (__IMPDEF_boolean "event 61 is not implemented, or filtering on event 61 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__4) : Bool)
    then
      (do
        let w__5 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 61 61 (_get_PMSNEVFR_EL1_Type_E61 w__5)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__6 ← (( do
    (__IMPDEF_boolean "event 60 is not implemented, or filtering on event 60 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__6) : Bool)
    then
      (do
        let w__7 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 60 60 (_get_PMSNEVFR_EL1_Type_E60 w__7)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

def eventFilterPart1 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__8 ← (( do
    (__IMPDEF_boolean "event 59 is not implemented, or filtering on event 59 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__8) : Bool)
    then
      (do
        let w__9 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 59 59 (_get_PMSNEVFR_EL1_Type_E59 w__9)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__10 ← (( do
    (__IMPDEF_boolean "event 58 is not implemented, or filtering on event 58 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__10) : Bool)
    then
      (do
        let w__11 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 58 58 (_get_PMSNEVFR_EL1_Type_E58 w__11)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__12 ← (( do
    (__IMPDEF_boolean "event 57 is not implemented, or filtering on event 57 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__12) : Bool)
    then
      (do
        let w__13 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 57 57 (_get_PMSNEVFR_EL1_Type_E57 w__13)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__14 ← (( do
    (__IMPDEF_boolean "event 56 is not implemented, or filtering on event 56 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__14) : Bool)
    then
      (do
        let w__15 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 56 56 (_get_PMSNEVFR_EL1_Type_E56 w__15)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart1_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart1 r tail = (do
  let w__8 ← (( do
    (__IMPDEF_boolean "event 59 is not implemented, or filtering on event 59 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__8) : Bool)
    then
      (do
        let w__9 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 59 59 (_get_PMSNEVFR_EL1_Type_E59 w__9)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__10 ← (( do
    (__IMPDEF_boolean "event 58 is not implemented, or filtering on event 58 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__10) : Bool)
    then
      (do
        let w__11 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 58 58 (_get_PMSNEVFR_EL1_Type_E58 w__11)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__12 ← (( do
    (__IMPDEF_boolean "event 57 is not implemented, or filtering on event 57 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__12) : Bool)
    then
      (do
        let w__13 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 57 57 (_get_PMSNEVFR_EL1_Type_E57 w__13)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__14 ← (( do
    (__IMPDEF_boolean "event 56 is not implemented, or filtering on event 56 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__14) : Bool)
    then
      (do
        let w__15 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 56 56 (_get_PMSNEVFR_EL1_Type_E56 w__15)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

def eventFilterPart2 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__16 ← (( do
    (__IMPDEF_boolean "event 55 is not implemented, or filtering on event 55 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__16) : Bool)
    then
      (do
        let w__17 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 55 55 (_get_PMSNEVFR_EL1_Type_E55 w__17)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__18 ← (( do
    (__IMPDEF_boolean "event 54 is not implemented, or filtering on event 54 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__18) : Bool)
    then
      (do
        let w__19 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 54 54 (_get_PMSNEVFR_EL1_Type_E54 w__19)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__20 ← (( do
    (__IMPDEF_boolean "event 53 is not implemented, or filtering on event 53 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__20) : Bool)
    then
      (do
        let w__21 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 53 53 (_get_PMSNEVFR_EL1_Type_E53 w__21)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__22 ← (( do
    (__IMPDEF_boolean "event 52 is not implemented, or filtering on event 52 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__22) : Bool)
    then
      (do
        let w__23 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 52 52 (_get_PMSNEVFR_EL1_Type_E52 w__23)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart2_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart2 r tail = (do
  let w__16 ← (( do
    (__IMPDEF_boolean "event 55 is not implemented, or filtering on event 55 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__16) : Bool)
    then
      (do
        let w__17 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 55 55 (_get_PMSNEVFR_EL1_Type_E55 w__17)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__18 ← (( do
    (__IMPDEF_boolean "event 54 is not implemented, or filtering on event 54 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__18) : Bool)
    then
      (do
        let w__19 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 54 54 (_get_PMSNEVFR_EL1_Type_E54 w__19)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__20 ← (( do
    (__IMPDEF_boolean "event 53 is not implemented, or filtering on event 53 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__20) : Bool)
    then
      (do
        let w__21 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 53 53 (_get_PMSNEVFR_EL1_Type_E53 w__21)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__22 ← (( do
    (__IMPDEF_boolean "event 52 is not implemented, or filtering on event 52 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__22) : Bool)
    then
      (do
        let w__23 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 52 52 (_get_PMSNEVFR_EL1_Type_E52 w__23)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

def eventFilterPart3 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__24 ← (( do
    (__IMPDEF_boolean "event 51 is not implemented, or filtering on event 51 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__24) : Bool)
    then
      (do
        let w__25 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 51 51 (_get_PMSNEVFR_EL1_Type_E51 w__25)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__26 ← (( do
    (__IMPDEF_boolean "event 50 is not implemented, or filtering on event 50 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__26) : Bool)
    then
      (do
        let w__27 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 50 50 (_get_PMSNEVFR_EL1_Type_E50 w__27)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__28 ← (( do
    (__IMPDEF_boolean "event 49 is not implemented, or filtering on event 49 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__28) : Bool)
    then
      (do
        let w__29 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 49 49 (_get_PMSNEVFR_EL1_Type_E49 w__29)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__30 ← (( do
    (__IMPDEF_boolean "event 48 is not implemented, or filtering on event 48 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__30) : Bool)
    then
      (do
        let w__31 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 48 48 (_get_PMSNEVFR_EL1_Type_E48 w__31)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart3_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart3 r tail = (do
  let w__24 ← (( do
    (__IMPDEF_boolean "event 51 is not implemented, or filtering on event 51 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__24) : Bool)
    then
      (do
        let w__25 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 51 51 (_get_PMSNEVFR_EL1_Type_E51 w__25)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__26 ← (( do
    (__IMPDEF_boolean "event 50 is not implemented, or filtering on event 50 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__26) : Bool)
    then
      (do
        let w__27 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 50 50 (_get_PMSNEVFR_EL1_Type_E50 w__27)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__28 ← (( do
    (__IMPDEF_boolean "event 49 is not implemented, or filtering on event 49 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__28) : Bool)
    then
      (do
        let w__29 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 49 49 (_get_PMSNEVFR_EL1_Type_E49 w__29)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__30 ← (( do
    (__IMPDEF_boolean "event 48 is not implemented, or filtering on event 48 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__30) : Bool)
    then
      (do
        let w__31 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 48 48 (_get_PMSNEVFR_EL1_Type_E48 w__31)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

def eventFilterPart4 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__32 ← (( do
    (__IMPDEF_boolean "event 31 is not implemented, or filtering on event 31 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__32) : Bool)
    then
      (do
        let w__33 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 31 31 (_get_PMSNEVFR_EL1_Type_E31 w__33)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__34 ← (( do
    (__IMPDEF_boolean "event 30 is not implemented, or filtering on event 30 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__34) : Bool)
    then
      (do
        let w__35 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 30 30 (_get_PMSNEVFR_EL1_Type_E30 w__35)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__36 ← (( do
    (__IMPDEF_boolean "event 29 is not implemented, or filtering on event 29 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__36) : Bool)
    then
      (do
        let w__37 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 29 29 (_get_PMSNEVFR_EL1_Type_E29 w__37)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__38 ← (( do
    (__IMPDEF_boolean "event 28 is not implemented, or filtering on event 28 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__38) : Bool)
    then
      (do
        let w__39 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 28 28 (_get_PMSNEVFR_EL1_Type_E28 w__39)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart4_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart4 r tail = (do
  let w__32 ← (( do
    (__IMPDEF_boolean "event 31 is not implemented, or filtering on event 31 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__32) : Bool)
    then
      (do
        let w__33 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 31 31 (_get_PMSNEVFR_EL1_Type_E31 w__33)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__34 ← (( do
    (__IMPDEF_boolean "event 30 is not implemented, or filtering on event 30 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__34) : Bool)
    then
      (do
        let w__35 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 30 30 (_get_PMSNEVFR_EL1_Type_E30 w__35)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__36 ← (( do
    (__IMPDEF_boolean "event 29 is not implemented, or filtering on event 29 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__36) : Bool)
    then
      (do
        let w__37 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 29 29 (_get_PMSNEVFR_EL1_Type_E29 w__37)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__38 ← (( do
    (__IMPDEF_boolean "event 28 is not implemented, or filtering on event 28 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__38) : Bool)
    then
      (do
        let w__39 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 28 28 (_get_PMSNEVFR_EL1_Type_E28 w__39)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

def eventFilterPart5 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__40 ← (( do
    (__IMPDEF_boolean "event 27 is not implemented, or filtering on event 27 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__40) : Bool)
    then
      (do
        let w__41 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 27 27 (_get_PMSNEVFR_EL1_Type_E27 w__41)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__42 ← (( do
    (__IMPDEF_boolean "event 26 is not implemented, or filtering on event 26 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__42) : Bool)
    then
      (do
        let w__43 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 26 26 (_get_PMSNEVFR_EL1_Type_E26 w__43)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__44 ← (( do
    (__IMPDEF_boolean "event 25 is not implemented, or filtering on event 25 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__44) : Bool)
    then
      (do
        let w__45 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 25 25 (_get_PMSNEVFR_EL1_Type_E25 w__45)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__46 ← (( do
    (__IMPDEF_boolean "event 24 is not implemented, or filtering on event 24 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__46) : Bool)
    then
      (do
        let w__47 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 24 24 (_get_PMSNEVFR_EL1_Type_E24 w__47)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart5_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart5 r tail = (do
  let w__40 ← (( do
    (__IMPDEF_boolean "event 27 is not implemented, or filtering on event 27 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__40) : Bool)
    then
      (do
        let w__41 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 27 27 (_get_PMSNEVFR_EL1_Type_E27 w__41)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__42 ← (( do
    (__IMPDEF_boolean "event 26 is not implemented, or filtering on event 26 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__42) : Bool)
    then
      (do
        let w__43 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 26 26 (_get_PMSNEVFR_EL1_Type_E26 w__43)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__44 ← (( do
    (__IMPDEF_boolean "event 25 is not implemented, or filtering on event 25 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__44) : Bool)
    then
      (do
        let w__45 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 25 25 (_get_PMSNEVFR_EL1_Type_E25 w__45)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__46 ← (( do
    (__IMPDEF_boolean "event 24 is not implemented, or filtering on event 24 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__46) : Bool)
    then
      (do
        let w__47 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 24 24 (_get_PMSNEVFR_EL1_Type_E24 w__47)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

def eventFilterPart6 (r : BitVec 64) (tail : BitVec 64 → SailM Unit) : SailM Unit := do
  let w__48 ← (( do
    (__IMPDEF_boolean "event 15 is not implemented, or filtering on event 15 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__48) : Bool)
    then
      (do
        let w__49 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 15 15 (_get_PMSNEVFR_EL1_Type_E15 w__49)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__50 ← (( do
    (__IMPDEF_boolean "event 14 is not implemented, or filtering on event 14 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__50) : Bool)
    then
      (do
        let w__51 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 14 14 (_get_PMSNEVFR_EL1_Type_E14 w__51)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__52 ← (( do
    (__IMPDEF_boolean "event 13 is not implemented, or filtering on event 13 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__52) : Bool)
    then
      (do
        let w__53 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 13 13 (_get_PMSNEVFR_EL1_Type_E13 w__53)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__54 ← (( do
    (__IMPDEF_boolean "event 12 is not implemented, or filtering on event 12 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__54) : Bool)
    then
      (do
        let w__55 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 12 12 (_get_PMSNEVFR_EL1_Type_E12 w__55)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r

theorem eventFilterPart6_eq (r : BitVec 64) (tail : BitVec 64 → SailM Unit) :
    eventFilterPart6 r tail = (do
  let w__48 ← (( do
    (__IMPDEF_boolean "event 15 is not implemented, or filtering on event 15 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__48) : Bool)
    then
      (do
        let w__49 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 15 15 (_get_PMSNEVFR_EL1_Type_E15 w__49)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__50 ← (( do
    (__IMPDEF_boolean "event 14 is not implemented, or filtering on event 14 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__50) : Bool)
    then
      (do
        let w__51 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 14 14 (_get_PMSNEVFR_EL1_Type_E14 w__51)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__52 ← (( do
    (__IMPDEF_boolean "event 13 is not implemented, or filtering on event 13 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__52) : Bool)
    then
      (do
        let w__53 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 13 13 (_get_PMSNEVFR_EL1_Type_E13 w__53)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  let w__54 ← (( do
    (__IMPDEF_boolean "event 12 is not implemented, or filtering on event 12 is not supported") ) :
    SailM Bool )
  let r ← (( do
    if ((! w__54) : Bool)
    then
      (do
        let w__55 ← (( do readReg PMSNEVFR_EL1 ) : SailM (BitVec 64) )
        let r :=
          ((Sail.BitVec.updateSubrange r 12 12 (_get_PMSNEVFR_EL1_Type_E12 w__55)) : (BitVec 64))
        (pure (r)))
    else (pure (r)) ) : SailM (BitVec 64) )
  tail r
  ) := by rfl

theorem eventFilterSource (value : BitVec 64) :
    _root_.ArmFull.Functions.__set_PMSNEVFR_EL1 value = (eventFilterPart0 value
                                                         (fun r =>
                                                          (eventFilterPart1 r
                                                           (fun r =>
                                                            (eventFilterPart2 r (fun r =>
                                                                (eventFilterPart3 r (fun r =>
                                                                (eventFilterPart4 r (fun r =>
                                                                (eventFilterPart5 r (fun r =>
                                                                (eventFilterPart6 r (fun r =>
                                                                (writeReg Register.PMSNEVFR_EL1
                                                                r))))))))))))))) :=
      by
  unfold _root_.ArmFull.Functions.__set_PMSNEVFR_EL1 eventFilterPart0 eventFilterPart1
    eventFilterPart2 eventFilterPart3 eventFilterPart4 eventFilterPart5 eventFilterPart6
  rfl

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
