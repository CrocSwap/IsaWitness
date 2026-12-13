/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.ModelIface.Step.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: LSE128 128-bit Atomics (`LDCLRP`, `LDSETP`, `SWPP`)

Uses v2.5 `Call.query` (`bigEndianQuery`) for the post-`MemAtomic` `BigEndian` call.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.FeatureGate IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.Atomic128
noncomputable section

/-- Boundary-safe LSE128 operation tag so `Forms/` modules never mention `MemAtomicOp_*`. -/
inductive Lse128Op where
  | clr | set | swp
  deriving DecidableEq

def Lse128Op.toMem : Lse128Op → MemAtomicOp
  | .clr => .MemAtomicOp_BIC
  | .set => .MemAtomicOp_ORR
  | .swp => .MemAtomicOp_SWP

/-- Minimal 3-field projection needed for `BigEndian` at EL0 (`EL`, `nRW`, `FeatureImpl`). -/
def bigEndCfg (s : State) := (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl)

/-- Shared 128-bit atomic execution program (`LDCLRP`, `LDSETP`, `SWPP`). -/
def atomic128Prog (deadSite : Nat) (op : Lse128Op) (acquire release : Bool) (Rn Rt Rt2 : BitVec 5) :
    Prog :=
  .bump deadSite <|
  .peek (storeData 64 Rt) fun v1 =>
  .peek (storeData 64 Rt2) fun v2 =>
  accAtomicOpProg op.toMem acquire release (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  bigEndProg fun be1 =>
  let storeVal : BitVec 128 := if be1 then v1 +++ v2 else v2 +++ v1
  .choose 6 (.bits 128) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal storeVal acc)) fun data =>
  bigEndProg fun be2 =>
  if be2 then
    setX Rt (Sail.BitVec.extractLsb data 127 64) (setX Rt2 (Sail.BitVec.extractLsb data 63 0) .done)
  else
    setX Rt (Sail.BitVec.extractLsb data 63 0) (setX Rt2 (Sail.BitVec.extractLsb data 127 64) .done)

/-- `FEAT_LSE128` + `Rt = 31`/`Rt2 = 31` UNDEF guard + optional pre-EOD dead draw + EOD. -/
def lse128DecodeProg (bti : Bool) (Rt Rt2 : BitVec 5) (preEodSite : Option Nat) (p : Prog) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LSE128)
    (if (Rt == 31#5) || (Rt2 == 31#5) then
      eodW bti (.raise fun _ => .Error_Undefined ())
    else match preEodSite with
      | some site => .bump site (eodW bti p)
      | none => eodW bti p)
    (eodW bti (.raise fun _ => .Error_Undefined ()))

end
end IsaWitness.Std.LdstKit.Atomic128
