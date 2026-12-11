/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Base.Draw

public section

-- CORE: Normalizes the EL0 exception-routing queries into tests that preserve each model draw site.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.SimdAccess

noncomputable section

@[expose]
def hasEL2 (r : Regs) : Bool := featureAt r .FEAT_AA64EL2
@[expose]
def hasEL3 (r : Regs) : Bool := featureAt r .FEAT_AA64EL3
@[expose]
def nonSecure (r : Regs) : Bool := _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get r)) == 1#1
@[expose]
def secureEL2 (r : Regs) : Bool := featureAt r .FEAT_SEL2
@[expose]
def secureEL2Allowed (r : Regs) : Bool := _get_SCR_EL3_Type_EEL2 (Register.SCR_EL3.get r) == 1#1

@[expose]
def el2At (r : Regs) : Bool :=
  hasEL2 r && (!hasEL3 r || nonSecure r || (secureEL2 r && secureEL2Allowed r))

@[expose]
def el2Sites (r : Regs) : List Nat :=
  if hasEL2 r && hasEL3 r then
    if !nonSecure r && secureEL2 r then [490, 490, 487, 488] else [490]
  else []

@[expose]
def hostBits (r : Regs) : Bool :=
  (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) +++ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r)) == 0b11#2

@[expose]
def hostAt (r : Regs) : Bool :=
  featureAt r .FEAT_VHE && el2At r && hostBits r

@[expose]
def hostSites (r : Regs) : List Nat :=
  if featureAt r .FEAT_VHE then
    (if hasEL3 r then [490, 487, 488] else [487, 488]) ++ el2Sites r
  else []

@[expose]
def testRegs (c : Regs → Bool) (yes no : Prog) : Prog :=
  .test (fun s => c s.regs) yes no

@[expose]
def askEL2 (k : Bool → Prog) : Prog :=
  testRegs hasEL2
    (testRegs hasEL3
      (.bump 490 (testRegs nonSecure (k true)
        (testRegs secureEL2
          (BtiStep.bumps [490, 487, 488] (testRegs secureEL2Allowed (k true) (k false)))
          (k false))))
      (k true))
    (k false)

@[expose]
def askHost (k : Bool → Prog) : Prog :=
  let ifEL2 := askEL2 fun enabled =>
    if enabled then testRegs hostBits (k true) (k false) else k false
  testRegs (fun r => featureAt r .FEAT_VHE)
    (testRegs hasEL3 (.bump 490 (BtiStep.bumps [487, 488] ifEL2)) (BtiStep.bumps [487, 488] ifEL2))
    (k false)

@[expose]
def fpTrap (el : BitVec 2) : Prog :=
  .call (fun _ => .exc (.fpAccessTrap el)) (fun _ => .done)

@[expose]
def el3TrapEnabled (r : Regs) : Bool :=
  _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get r) == 1#1

@[expose]
def el3TrapUndefined (r : Regs) : Bool :=
  haltedAt r &&
    (_get_EDSCR_Type_SDD (Sail.BitVec.updateSubrange (Register._EDSCR.get r) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get r) 29 2)) == 1#1)

@[expose]
def el2TrapUsesFpen (r : Regs) : Bool :=
  featureAt r .FEAT_VHE && (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) == 1#1)

@[expose]
def el2TrapFpenDisabled (r : Regs) : Bool :=
  let fpen := _get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r)
  (Sail.BitVec.extractLsb fpen 0 0 == 0#1) ||
    (fpen == 1#2 && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 1#1)

@[expose]
def el2TrapTfp (r : Regs) : Bool :=
  _get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get r) == 1#1

@[expose]
def checkEL3 (p : Prog) : Prog :=
  testRegs (fun r => hasEL3 r && el3TrapEnabled r)
    (testRegs el3TrapUndefined (.raise (fun _ => .Error_Undefined ())) (fpTrap EL3)) p
@[expose]
def afterEL2Query (p : Prog) (enabled : Bool) : Prog :=
  if enabled then
    testRegs el2TrapUsesFpen
      (.bump 2416 (testRegs el2TrapFpenDisabled (fpTrap EL2) (checkEL3 p)))
      (testRegs el2TrapTfp (fpTrap EL2) (checkEL3 p))
  else checkEL3 p

@[expose]
def checkCptr (p : Prog) : Prog := askEL2 (afterEL2Query p)

@[expose]
def el1FpenDisabled (r : Regs) : Bool :=
  let fpen := _get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get r)
  (Sail.BitVec.extractLsb fpen 0 0 == 0#1) || fpen == 1#2

@[expose]
def checkFpen (p : Prog) : Prog :=
  askHost fun host =>
    if host then checkCptr p
    else .bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr p))

@[expose]
def fullA64El1 (r : Regs) : Bool := _get_SMCR_EL1_Type_FA64 (Register.SMCR_EL1.get r) != 0#1
@[expose]
def fullA64El2 (r : Regs) : Bool := _get_SMCR_EL2_Type_FA64 (Register.SMCR_EL2.get r) != 0#1
@[expose]
def fullA64El3 (r : Regs) : Bool := _get_SMCR_EL3_Type_FA64 (Register.SMCR_EL3.get r) != 0#1

@[expose]
def askFullA64 (k : Bool → Prog) : Prog :=
  let check3 := testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)
  let check2 := askEL2 fun enabled => if enabled then
    testRegs fullA64El2 check3 (k false) else check3
  testRegs (fun r => featureAt r .FEAT_SME_FA64)
    (askHost fun host => if host then check2 else testRegs fullA64El1 check2 (k false))
    (k false)

def fullA64Plan (r : Regs) : Bool × List Nat :=
  if featureAt r .FEAT_SME_FA64 then
    if hostAt r || fullA64El1 r then
      (!(el2At r && !fullA64El2 r) && !(hasEL3 r && !fullA64El3 r), hostSites r ++ el2Sites r)
    else (false, hostSites r)
  else (false, [])

@[expose]
def streaming (r : Regs) : Bool := featureAt r .FEAT_SME && r.PSTATE.SM == 1#1

@[expose]
def smTrapRecord (seed : ExceptionRecord) (space : PASpace) (pa : BitVec 56) : ExceptionRecord :=
  { seed with
    exceptype := .Exception_SMEAccessTrap
    syndrome := 1#25
    syndrome2 := 0#24
    vaddress := 0#64
    ipavalid := false
    pavalid := false
    NS := 0#1
    ipaddress := 0#56
    paddress := { seed.paddress with paspace := space, address := pa }
    trappedsyscallinst := false }

@[expose]
def hcrTge (r : Regs) : Bool := _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 1#1

@[expose]
def enterStreamingTrap (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s => .exc (.takeException el (smTrapRecord seed sp pa) s.regs._PC 0)) (fun _ => .done)

@[expose]
def streamingTrap : Prog :=
  askEL2 fun enabled =>
    if enabled then testRegs hcrTge (enterStreamingTrap EL2) (enterStreamingTrap EL1)
    else enterStreamingTrap EL1

@[expose]
noncomputable def syndrome (s : State) : ExceptionRecord × State :=
  let seed := undefined_ExceptionRecord (nextLabel 721 s) ()
  let s1 := bumpState 721 s
  let space := undefined_PASpace (nextLabel 137 s1) ()
  let s2 := bumpState 137 s1
  let address := undefined_bitvector_at (nextLabel 6 s2) 56
  let s3 := bumpState 6 s2
  match seed s1, space s2, address s3 with
  | .ok rec _, .ok sp _, .ok pa _ => (smTrapRecord rec sp pa, s3)
  | _, _, _ => (default, s3)

def PreservesRegs (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

@[expose]
def checkStreaming (p : Prog) : Prog :=
  testRegs streaming (askFullA64 fun full => if full then p else streamingTrap) p

@[expose]
def checkAdvSimd (p : Prog) : Prog := checkFpen (checkStreaming p)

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
def accessReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3,
   .bBitVec_64 .SMCR_EL1, .bBitVec_64 .SMCR_EL2, .bBitVec_64 .SMCR_EL3,
   .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .pstate .SM, .field ._PC]

@[expose]
def ReadsRegs {α : Type} (ls : List Loc) (f : Regs → α) : Prop :=
  ∀ r r', Agree ls r r' → f r = f r'

variable {ls : List Loc}

end
end IsaWitness.Std.SimdAccess
