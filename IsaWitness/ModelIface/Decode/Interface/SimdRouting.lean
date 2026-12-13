/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Vocab

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.Std

@[expose] public section

/-- Field `lo`..`lo+len-1` of an instruction word, as the model's decoder slices it.
Reducible, so route data that uses it is definitionally the model text. -/
@[reducible, expose] def fld (w : BitVec 32) (lo len : Nat) := BitVec.slice w lo len

inductive Guard where
  | slice (lo width : Nat) (tag : BitVec width)
  | both (left right : Guard)
  | either (left right : Guard)
  | invert (guard : Guard)
  deriving DecidableEq

@[expose] def Guard.test (word : BitVec 32) : Guard → Bool
  | .slice lo width tag => word.extractLsb' lo width == tag
  | .both l r => l.test word && r.test word
  | .either l r => l.test word || r.test word
  | .invert g => !g.test word

-- CORE: a partial instruction mask may determine the result of a slice test.
@[expose] def sliceResult {n : Nat} (lo : Nat) (tag : BitVec n) (mask value : BitVec
    32) : Option Bool :=
  let maskBits := mask.extractLsb' lo n
  let valueBits := value.extractLsb' lo n
  if maskBits == BitVec.allOnes n then some (valueBits == tag)
  else if (tag &&& maskBits) != valueBits then some false
  else none

@[expose] def knownAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, b => b
  | a, some true => a
  | none, none => none

@[expose] def knownOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, b => b
  | a, some false => a
  | none, none => none

def known (observed : Bool) (checked : Option Bool) : Prop :=
  ∀ b, checked = some b → observed = b

@[expose] def Guard.determine (mask value : BitVec 32) : Guard → Option Bool
  | .slice lo _ tag => sliceResult lo tag mask value
  | .both l r => knownAnd (l.determine mask value) (r.determine mask value)
  | .either l r => knownOr (l.determine mask value) (r.determine mask value)
  | .invert g => (g.determine mask value).map not

structure Route where
  guard : Guard
  see : Int

structure Arm where
  route : Route
  execute : SailM Unit

@[expose] noncomputable def runSegment (word : BitVec 32) : List Arm → SailM Bool
  | [] => pure true
  | arm :: rest => do
    let permitted ← ((do
      if arm.route.guard.test word then do
        let previous ← ((do readReg Register.SEE) : SailM Int)
        pure (previous <b arm.route.see)
      else pure false) : SailM Bool)
    if permitted then do
      writeReg Register.SEE arm.route.see
      arm.execute
      pure false
    else runSegment word rest


def Route.matches (r : Route) (word : BitVec 32) (previous : Int) : Bool :=
  r.guard.test word && (previous <b r.see)

noncomputable def runArm (arm : Arm) (s : State) : EStateM.Result (Error exception) State Bool :=
  match arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } with
  | .ok _ t => .ok false t
  | .error e t => .error e t

@[expose] def Route.skipped (r : Route) (mask value : BitVec 32) (floor : Option Int)
    (excluded : List Guard) : Bool :=
  (r.guard.determine mask value == some false || (floor.any fun n => r.see ≤ n)) ||
    decide (r.guard ∈ excluded)

@[expose] def Rejects (word : BitVec 32) (excluded : List Guard) : Prop :=
  ∀ guard ∈ excluded, guard.test word = false

@[expose] def FromFloor (floor : Option Int) (seen : Int) : Prop :=
  ∀ n, floor = some n → n ≤ seen

@[expose] def skipSegment (routes : List Route) (mask value : BitVec 32) (floor : Option Int)
    (excluded : List Guard) : Bool :=
  routes.all (fun r => r.skipped mask value floor excluded)

@[expose] def selectTarget (mask value : BitVec 32) (floor : Option Int) (target : Int)
    (excluded : List Guard) : List Route → Bool
  | [] => false
  | route :: rest =>
    if route.see == target then route.guard.determine mask value == some true
    else route.skipped mask value floor excluded && selectTarget mask value floor target excluded
        rest

@[expose] def topMask : BitVec 32 := 0x0E000000#32

@[expose] noncomputable def runSegments (tail : SailM Unit) : List (SailM Bool) → SailM Unit
  | [] => tail
  | segment :: rest => do
    let skip ← segment
    if skip then runSegments tail rest else pure ()

theorem decodeSegments {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32) :
    (__DecodeA64_DataProcFPSIMD (real := real) pc word : SailM Unit) =
      runSegments (__DecodeA64_DataProcFPSIMD__seg15 pc word)
        [__DecodeA64_DataProcFPSIMD__seg0 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg1 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg2 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg3 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg4 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg5 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg6 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg7 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg8 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg9 (real := real) pc word,
         __DecodeA64_DataProcFPSIMD__seg10 pc word,
         __DecodeA64_DataProcFPSIMD__seg11 pc word,
         __DecodeA64_DataProcFPSIMD__seg12 pc word,
         __DecodeA64_DataProcFPSIMD__seg13 pc word,
         __DecodeA64_DataProcFPSIMD__seg14 (real := real) pc word] := by
  rfl


@[expose] noncomputable def terminalFallback : SailM Unit := do
  __ArmCertEndOfDecode ()
  sailThrow (.Error_Undefined ())

@[expose] noncomputable def runTerminal (word : BitVec 32) : List Arm → SailM Unit
  | [] => terminalFallback
  | arm :: rest => do
    let permitted ← ((do
      if arm.route.guard.test word then do
        let previous ← ((do readReg Register.SEE) : SailM Int)
        pure (previous <b arm.route.see)
      else pure false) : SailM Bool)
    if permitted then do
      writeReg Register.SEE arm.route.see
      arm.execute
    else runTerminal word rest

@[expose] def certifiedSegment (routes : List (List Route)) (index : Nat) (mask value : BitVec 32)
    (floor : Option Int) (target : Int) (excluded : List Guard := []) : Bool :=
  (routes.take index).all (fun segment => skipSegment segment mask value floor excluded) &&
    selectTarget mask value floor target excluded (routes[index]?.getD [])

end

end IsaWitness.ModelIface.Decode.SimdRouting
