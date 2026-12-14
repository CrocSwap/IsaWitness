/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.MissingSys.Decode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# Step theorem for `msr_imm` (`MissingSysStep` 11/11, D909)

Proves the `__DecodeA64 = Prog.run` step equation for `msr_imm_aarch64_instrs_system_register_cpsr`,
ported from v10 `Forms.System.Immediate` + `ImmediateComplete` using `MissingSys.Decode`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace IsaWitness.ModelIface.Decode.MissingSys.MsrImm

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]

/-! ## Local copies of `MsrImmediate` program defs (definitionally equal to `Missing11`) -/

def routingError (op1 op2 : BitVec 3) : Option String :=
  if op1 == 0#3 && op2 == 0#3 then some "CFINV"
  else if op1 == 0#3 && op2 == 1#3 then some "XAFLAG"
  else if op1 == 0#3 && op2 == 2#3 then some "AXFLAG"
  else none

def writePState (field : PSTATEField) (operand : BitVec 4) : Prog :=
  .call (fun _ => .sys (.writePState field operand)) (fun _ => .done)

def undefProg : Prog := .raise (fun _ => .Error_Undefined ())

def umaTrap (r : Regs) : Bool :=
  Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (Register.SCTLR_EL1.get r) 9 9) == 0#1

def trapThen (el : BitVec 2) (k : Prog) : Prog :=
  .call (fun _ => .exc (.systemAccessTrap el 24)) (fun _ => k)

def daifTrap (field : PSTATEField) (operand : BitVec 4) : Prog :=
  let k := writePState field operand
  askEL2 fun el2 =>
    if el2 then testRegs hcrTge (trapThen EL2 k) (trapThen EL1 k)
    else trapThen EL1 k

def daif (field : PSTATEField) (operand : BitVec 4) : Prog :=
  let trap := daifTrap field operand
  askHost fun host => if host then trap else testRegs umaTrap trap (writePState field operand)

def smeSelector (crm : BitVec 4) : BitVec 3 :=
  Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb crm 3 1)

def featureGate (feat : Feature) (field : PSTATEField) (crm : BitVec 4) : Prog :=
  testRegs (fun r => featureAt r feat) (writePState field crm) undefProg

def selected (op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  match op2 with
  | 1#3 => featureGate .FEAT_SSBS .PSTATEField_SSBS crm
  | 2#3 => featureGate .FEAT_DIT .PSTATEField_DIT crm
  | 3#3 =>
    if smeSelector crm == 1#3 then featureGate .FEAT_SME .PSTATEField_SVCRSM crm
    else if smeSelector crm == 2#3 then featureGate .FEAT_SME .PSTATEField_SVCRZA crm
    else if smeSelector crm == 3#3 then featureGate .FEAT_SME .PSTATEField_SVCRSMZA crm
    else undefProg
  | 4#3 => featureGate .FEAT_MTE .PSTATEField_TCO crm
  | 6#3 => daif .PSTATEField_DAIFSet crm
  | 7#3 => daif .PSTATEField_DAIFClr crm
  | _ => undefProg

def continuation (op1 op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  .bump 4662 (if op1 = 3#3 then .bump 4663 (selected op2 crm) else undefProg)

def complete (op1 op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  .call (fun _ => .sys (.accessCheck 0#2 op1 4#4 crm op2 31#5 0#1))
    (fun _ => continuation op1 op2 crm)

def msrImmBody (bti : Bool) (op1 op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  match routingError op1 op2 with
  | some next => .raise (fun _ => .Error_See next)
  | none => EodCases.eodW bti (complete op1 op2 crm)

/-! ## Sail-side decomposition -/

private def daifTrapSail : SailM Unit := do
  let w__22 ← (( do
    if ((← do (EL2Enabled ())) : Bool) then
      (do let w__21 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
          (pure ((((_get_HCR_EL2_Type_TGE w__21) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__22 : Bool) then (do (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)))
  else (do (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)))

private def daifRouteSail : SailM Unit := do
  let w__19 ← (( do
    if ((← do (IsInHost ())) : Bool) then (pure true)
    else
      (do let w__18 ← (( do readReg SCTLR_EL1 ) : SailM (BitVec 64) )
          (pure ((((_get_SCTLR_EL1_Type_UMA w__18) == 0#1) : Bool)))) ) : SailM Bool )
  if (w__19 : Bool) then daifTrapSail else pure ()

private def immediateField (op1 op2 : BitVec 3) (CRm : BitVec 4) : SailM PSTATEField := do
  match (BitVec.setWidth 6 (op1 +++ op2)) with
  | 0b000011 =>
    (do let w__5 ← (( do (HaveUAOExt ()) ) : SailM Bool )
        if ((! w__5) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
        (pure (PSTATEField.PSTATEField_UAO)))
  | 0b000100 =>
    (do let w__6 ← (( do (HavePANExt ()) ) : SailM Bool )
        if ((! w__6) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
        (pure (PSTATEField.PSTATEField_PAN)))
  | 0b000101 => (pure (PSTATEField.PSTATEField_SP))
  | 0b001000 =>
    (do
      let b__1 := CRm
      if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 3 1)) ==
          (0b000#3 : (BitVec 3))) : Bool) then
        (do let w__7 ← (( do (HaveFeatNMI ()) ) : SailM Bool )
            if ((! w__7) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
            (pure (PSTATEField.PSTATEField_ALLINT)))
      else
        (do
          if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 3 1)) ==
              (0b001#3 : (BitVec 3))) : Bool) then
            (do let w__8 ← (( do (HaveFeatEBEP ()) ) : SailM Bool )
                if ((! w__8) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
                (pure (PSTATEField.PSTATEField_PM)))
          else sailThrow (.Error_Undefined ())))
  | 0b011010 =>
    (do let w__9 ← (( do (HaveDITExt ()) ) : SailM Bool )
        if ((! w__9) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
        (pure (PSTATEField.PSTATEField_DIT)))
  | 0b011011 =>
    (do
      let b__3 := CRm
      if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__3 3 1)) ==
          (0b001#3 : (BitVec 3))) : Bool) then
        (do let w__10 ← (( do (HaveSME ()) ) : SailM Bool )
            if ((! w__10) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
            (pure (PSTATEField.PSTATEField_SVCRSM)))
      else
        (do
          if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__3 3 1)) ==
              (0b010#3 : (BitVec 3))) : Bool) then
            (do let w__11 ← (( do (HaveSME ()) ) : SailM Bool )
                if ((! w__11) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
                (pure (PSTATEField.PSTATEField_SVCRZA)))
          else
            (do
              if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__3 3 1)) ==
                  (0b011#3 : (BitVec 3))) : Bool) then
                (do let w__12 ← (( do (HaveSME ()) ) : SailM Bool )
                    if ((! w__12) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
                    (pure (PSTATEField.PSTATEField_SVCRSMZA)))
              else sailThrow (.Error_Undefined ()))))
  | 0b011100 =>
    (do let w__13 ← (( do (HaveMTEExt ()) ) : SailM Bool )
        if ((! w__13) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
        (pure (PSTATEField.PSTATEField_TCO)))
  | 0b011110 => (pure (PSTATEField.PSTATEField_DAIFSet))
  | 0b011111 => (pure (PSTATEField.PSTATEField_DAIFClr))
  | 0b011001 =>
    (do let w__14 ← (( do (HaveSSBSExt ()) ) : SailM Bool )
        if ((! w__14) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
        (pure (PSTATEField.PSTATEField_SSBS)))
  | _ => sailThrow (.Error_Undefined ())

private def immediateFinish (field : PSTATEField) (operand : BitVec 4) : SailM Unit := do
  let w__16 ← (( do
    (pure ((← do
          let w__15 ← (( do readReg PSTATE ) : SailM ProcState )
          (pure (((w__15.EL == EL0) : Bool)))) &&
        (((BEq.beq field PSTATEField.PSTATEField_DAIFSet) ||
          (BEq.beq field PSTATEField.PSTATEField_DAIFClr)) : Bool))) ) : SailM Bool )
  if w__16 then daifRouteSail else pure ()
  execute_aarch64_instrs_system_register_cpsr field operand

private def immediateRest (op2 : BitVec 3) (CRm : BitVec 4) (op1 : BitVec 3) : SailM Unit := do
  let min_EL ← (( do (undefined_bitvector_at (← occLabel 4662) 2) ) : SailM (BitVec 2) )
  let need_secure : Bool := false
  let b__0 := op1
  let (min_EL, need_secure) ← (( do
    if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) ==
        (0b00#2 : (BitVec 2))) : Bool) then
      (let min_EL : (BitVec 2) := EL1; (pure ((min_EL, need_secure))))
    else
      (do
        match b__0 with
        | 0b010 => (let min_EL : (BitVec 2) := EL1; (pure ((min_EL, need_secure))))
        | 0b011 => (let min_EL : (BitVec 2) := EL0; (pure ((min_EL, need_secure))))
        | 0b100 => (let min_EL : (BitVec 2) := EL2; (pure ((min_EL, need_secure))))
        | 0b101 =>
          (do let w__0 ← (( do (HaveVirtHostExt ()) ) : SailM Bool )
              if ((! w__0) : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
              let min_EL : (BitVec 2) := EL2; (pure ((min_EL, need_secure))))
        | 0b110 => (let min_EL : (BitVec 2) := EL3; (pure ((min_EL, need_secure))))
        | _ =>
          (let min_EL : (BitVec 2) := EL1; let need_secure : Bool := true
           (pure ((min_EL, need_secure))))) ) : SailM ((BitVec 2) × Bool) )
  let min_EL := min_EL
  let w__4 ← (( do
    if ((← do
         let w__1 ← (( do readReg PSTATE ) : SailM ProcState )
         (pure ((((BitVec.toNat w__1.EL) <b (BitVec.toNat min_EL)) : Bool)))) : Bool)
    then (pure true)
    else
      (do
        if ((need_secure : Bool) : Bool) then
          (do let w__2 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
              (pure (((bne w__2 SecurityState.SS_Secure) : Bool))))
        else (pure false)) ) : SailM Bool )
  if (w__4 : Bool) then sailThrow (.Error_Undefined ()) else (pure (()))
  let operand : (BitVec 4) := CRm
  let field ← (( do (undefined_PSTATEField (← occLabel 4663) ()) ) : SailM PSTATEField )
  let field ← immediateField op1 op2 CRm
  immediateFinish field operand

private def bodyFields (op2 : BitVec 3) (CRm : BitVec 4) (op1 : BitVec 3) : SailM Unit := do
  AArch64_CheckSystemAccess 0b00#2 op1 0b0100#4 CRm op2 0b11111#5 0#1
  immediateRest op2 CRm op1

private def routedBody (op1 op2 : BitVec 3) (crm : BitVec 4) : SailM Unit :=
  match routingError op1 op2 with
  | some next => sailThrow (.Error_See next)
  | none => do __ArmCertEndOfDecode (); bodyFields op2 crm op1

private theorem decode_fields (op1 op2 : BitVec 3) (crm : BitVec 4) :
    decode_msr_imm_aarch64_instrs_system_register_cpsr op2 crm op1 = routedBody op1 op2 crm := by
  unfold decode_msr_imm_aarch64_instrs_system_register_cpsr routedBody routingError bodyFields
  by_cases c : (op1 == 0#3 && op2 == 0#3) = true
  · simp only [c, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl
  · by_cases y : (op1 == 0#3 && op2 == 1#3) = true
    · simp only [c, y, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte, bind_assoc,
        pure_bind] <;> rfl
    · by_cases a : (op1 == 0#3 && op2 == 2#3) = true
      · simp only [c, y, a, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte, bind_assoc,
          pure_bind] <;> rfl
      · simp only [c, y, a, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
          immediateRest, immediateField, immediateFinish, daifRouteSail, daifTrapSail,
          bind_assoc, pure_bind] <;> rfl

/-! ## Execution equivalence -/

private theorem pstate_get (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl
private theorem bump_regs (k : Nat) (s : State) : (bumpState k s).regs = s.regs := rfl

private theorem opCases (op : BitVec 3) :
    op = 0#3 ∨ op = 1#3 ∨ op = 2#3 ∨ op = 3#3 ∨
    op = 4#3 ∨ op = 5#3 ∨ op = 6#3 ∨ op = 7#3 := by
  have bound := op.isLt
  have h : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨
      op.toNat = 4 ∨ op.toNat = 5 ∨ op.toNat = 6 ∨ op.toNat = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;>
    first | exact Or.inl (BitVec.eq_of_toNat_eq h)
          | exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
          | exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (BitVec.eq_of_toNat_eq h)))))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (BitVec.eq_of_toNat_eq h)))))))

private theorem deny_run (op1 op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (ne : op1 ≠ 3#3) :
    immediateRest op2 crm op1 s = .error (.User (.Error_Undefined ())) (bumpState 4662 s) := by
  have less1 : (EL0.toNat <b EL1.toNat) = true := rfl
  have less2 : (EL0.toNat <b EL2.toNat) = true := rfl
  have less3 : (EL0.toNat <b EL3.toNat) = true := rfl
  cases hv : featureAt s.regs .FEAT_VHE <;>
    rcases opCases op1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact (ne rfl).elim
    | simp (config := { decide := true }) only [immediateRest, bind, EStateM.bind,
        hRun.occLabel_run, ArmFull.occLabel, PreSail.undefined_bitvector_at, PreSail.chooseAt,
        PreSail.readReg_apply, pstate_get, bump_regs, el0, less1, less2, less3, pure, EStateM.pure,
        get, getThe, MonadStateOf.get, EStateM.get, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw, HaveVirtHostExt, hEnd.feature_run, hv,
        Bool.true_eq, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, ite_false] <;>
      rfl

private def daifSail (field : PSTATEField) (operand : BitVec 4) : SailM Unit := do
  daifRouteSail
  execute_aarch64_instrs_system_register_cpsr field operand

private theorem writePState_run (field : PSTATEField) (operand : BitVec 4) (s : State) :
    (writePState field operand).run s =
      execute_aarch64_instrs_system_register_cpsr field operand s := by
  simp only [writePState, Prog.run, Call.run, SysOp.run, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  cases execute_aarch64_instrs_system_register_cpsr field operand s <;> rfl

private theorem trapThen_run (el : BitVec 2) (field : PSTATEField) (operand : BitVec 4) (s : State)
    :
    (trapThen el (writePState field operand)).run s =
      (do AArch64_SystemAccessTrap el 24
          execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) s := by
  simp only [trapThen, Prog.run, Call.run, Exc.run, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get, writePState_run]

private theorem daifTrap_run (field : PSTATEField) (operand : BitVec 4) (s : State)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do daifTrapSail
        execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) s =
      (daifTrap field operand).run s := by
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have he := hSimd.el2Query_run s h32 h64
  change EL2Enabled () s = .ok (el2At s.regs) t at he
  have tge (r : Regs) : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 1#1) = hcrTge r := rfl
  cases en : el2At s.regs <;> cases ht : hcrTge t.regs <;>
    simp only [daifTrapSail, daifTrap, bind_assoc, hSimd.askEL2_run, he, en, PreSail.readReg_apply,
      bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_false, testRegs, Prog.run,
      show BtiStep.bumpsState (el2Sites s.regs) s = t from rfl, tge, ht, trapThen_run] <;> rfl

private theorem daif_run (field : PSTATEField) (operand : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    daifSail field operand s = (daif field operand).run s := by
  let t := BtiStep.bumpsState (hostSites s.regs) s
  have ht : t.regs = s.regs := hBti.bumpsState_regs _ _
  have hh := hSimd.isInHost_run s el0 h32 h64
  have htrap := daifTrap_run field operand t (by rwa [ht]) (by rwa [ht])
  change IsInHost () s = .ok (hostAt s.regs) t at hh
  have umaEq (r : Regs) :
      (_get_SCTLR_EL1_Type_UMA (Register.SCTLR_EL1.get r) == 0#1) = umaTrap r := rfl
  cases host : hostAt s.regs <;> cases uma : umaTrap t.regs <;>
    simp only [daifSail, daifRouteSail, daif, bind_assoc, hSimd.askHost_run, host, hh,
      PreSail.readReg_apply, bind, EStateM.bind, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_false,
      testRegs, Prog.run, show BtiStep.bumpsState (hostSites s.regs) s = t from rfl, umaEq, uma,
      writePState_run] <;>
    first | exact htrap | rfl

private def permitSail (op2 : BitVec 3) (crm : BitVec 4) : SailM Unit := do
  let _ ← undefined_PSTATEField (← occLabel 4663) ()
  let field ← immediateField 3#3 op2 crm
  immediateFinish field crm

private theorem permit_run (op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) :
    immediateRest op2 crm 3#3 s = permitSail op2 crm (bumpState 4662 s) := by
  have equal : (EL0.toNat <b EL0.toNat) = false := rfl
  simp (config := { decide := true }) only [immediateRest, bind, EStateM.bind, hRun.occLabel_run,
    ArmFull.occLabel, PreSail.undefined_bitvector_at, PreSail.chooseAt, PreSail.readReg_apply,
    pstate_get, bump_regs, el0, equal, pure, EStateM.pure, get, getThe, MonadStateOf.get,
    EStateM.get, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_false]
  rfl

private def isDaif (field : PSTATEField) : Bool :=
  field == .PSTATEField_DAIFSet || field == .PSTATEField_DAIFClr

private def finishProg (field : PSTATEField) (operand : BitVec 4) : Prog :=
  if isDaif field then daif field operand else writePState field operand

private theorem finishSail_eq (field : PSTATEField) (operand : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) :
    immediateFinish field operand s =
      (if isDaif field then daifSail field operand s
       else execute_aarch64_instrs_system_register_cpsr field operand s) := by
  simp only [immediateFinish, daifSail, bind, EStateM.bind, PreSail.readReg_apply, pstate_get,
    el0, show (EL0 == EL0) = true from rfl, Bool.true_and, isDaif, pure, EStateM.pure]
  split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ite_true, ite_false, EStateM.bind]

private theorem finishProg_run (field : PSTATEField) (operand : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    immediateFinish field operand s = (finishProg field operand).run s := by
  rw [finishSail_eq _ _ _ el0]
  unfold finishProg
  split <;> first | exact daif_run _ _ _ el0 h32 h64 | exact (writePState_run _ _ _).symm

private theorem selectedFull_run (op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do let field ← immediateField 3#3 op2 crm; immediateFinish field crm : SailM Unit) s =
      (selected op2 crm).run s := by
  have evaluate {m : SailM PSTATEField} (v : PSTATEField) (h : m s = .ok v s) :
      (do let field ← m; immediateFinish field crm : SailM Unit) s = (finishProg v crm).run s := by
    rw [hReg.bind_okS h, finishProg_run _ _ _ el0 h32 h64]
  have reject {m : SailM PSTATEField} (h : m s = .error (.User (.Error_Undefined ())) s) :
      (do let field ← m; immediateFinish field crm : SailM Unit) s = undefProg.run s := by
    simp only [bind, EStateM.bind, h, undefProg, Prog.run, get, getThe, MonadStateOf.get,
      EStateM.get, sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw]
  rcases opCases op2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject rfl
  · cases hf : featureAt s.regs .FEAT_SSBS
    · rw [show (selected 1#3 crm).run s = undefProg.run s by
        simp only [selected, featureGate, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, hf, Bool.false_eq_true, ite_false]]
      apply reject
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 1#3) = 25#6 from rfl]
      change (do let b ← HaveSSBSExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_SSBS : SailM PSTATEField) s = _
      simp only [HaveSSBSExt, hEnd.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_false, Bool.true_eq, ↓reduceIte, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
    · rw [show (selected 1#3 crm).run s = (finishProg .PSTATEField_SSBS crm).run s by
        simp only [selected, featureGate, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, hf, Bool.true_eq, ↓reduceIte]; rfl]
      apply evaluate
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 1#3) = 25#6 from rfl]
      change (do let b ← HaveSSBSExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_SSBS : SailM PSTATEField) s = _
      simp only [HaveSSBSExt, hEnd.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
  · cases hf : featureAt s.regs .FEAT_DIT
    · rw [show (selected 2#3 crm).run s = undefProg.run s by
        simp only [selected, featureGate, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, hf, Bool.false_eq_true, ite_false]]
      apply reject
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 2#3) = 26#6 from rfl]
      change (do let b ← HaveDITExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_DIT : SailM PSTATEField) s = _
      simp only [HaveDITExt, hEnd.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_false, Bool.true_eq, ↓reduceIte, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
    · rw [show (selected 2#3 crm).run s = (finishProg .PSTATEField_DIT crm).run s by
        simp only [selected, featureGate, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, hf, Bool.true_eq, ↓reduceIte]; rfl]
      apply evaluate
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 2#3) = 26#6 from rfl]
      change (do let b ← HaveDITExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_DIT : SailM PSTATEField) s = _
      simp only [HaveDITExt, hEnd.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
  · have concat : (3#3 +++ 3#3) = 27#6 := rfl
    have high : Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb crm 3 1) =
        smeSelector crm := rfl
    by_cases one : (smeSelector crm == 1#3) = true
    · simp only [immediateField, BitVec.setWidth_eq, concat, high, one, ite_true, selected]
      all_goals cases hf : featureAt s.regs .FEAT_SME
      all_goals simp only [HaveSME, hEnd.feature_run, hf, featureGate, testRegs, Prog.run, bind,
        EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
        sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
        undefProg, finishProg_run _ _ s el0 h32 h64] <;> rfl
    · by_cases two : (smeSelector crm == 2#3) = true
      · simp only [immediateField, BitVec.setWidth_eq, concat, high, one, two, ite_true, ite_false,
          selected]
        all_goals cases hf : featureAt s.regs .FEAT_SME
        all_goals simp only [HaveSME, hEnd.feature_run, hf, featureGate, testRegs, Prog.run, bind,
          EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
          Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
          sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
          undefProg, finishProg_run _ _ s el0 h32 h64] <;> rfl
      · by_cases three : (smeSelector crm == 3#3) = true
        · simp only [immediateField, BitVec.setWidth_eq, concat, high, one, two, three, ite_true,
            ite_false, selected]
          all_goals cases hf : featureAt s.regs .FEAT_SME
          all_goals simp only [HaveSME, hEnd.feature_run, hf, featureGate, testRegs, Prog.run, bind,
            EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
            Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
            sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
            undefProg, finishProg_run _ _ s el0 h32 h64] <;> rfl
        · simp only [selected, one, two, three, ite_false]
          apply reject
          simp only [immediateField, BitVec.setWidth_eq, concat, high, one, two, three,
            Bool.false_eq_true, ite_false]
          rfl
  · cases hf : featureAt s.regs .FEAT_MTE
    · rw [show (selected 4#3 crm).run s = undefProg.run s by
        simp only [selected, featureGate, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, hf, Bool.false_eq_true, ite_false]]
      apply reject
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 4#3) = 28#6 from rfl]
      change (do let b ← HaveMTEExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_TCO : SailM PSTATEField) s = _
      simp only [HaveMTEExt, hEnd.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_false, Bool.true_eq, ↓reduceIte, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
    · rw [show (selected 4#3 crm).run s = (finishProg .PSTATEField_TCO crm).run s by
        simp only [selected, featureGate, testRegs, Prog.run, bind, EStateM.bind, get, getThe,
          MonadStateOf.get, EStateM.get, hf, Bool.true_eq, ↓reduceIte]; rfl]
      apply evaluate
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 4#3) = 28#6 from rfl]
      change (do let b ← HaveMTEExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_TCO : SailM PSTATEField) s = _
      simp only [HaveMTEExt, hEnd.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
  · exact reject rfl
  · exact evaluate _ rfl
  · exact evaluate _ rfl

private theorem continuation_run (op1 op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    immediateRest op2 crm op1 s = (continuation op1 op2 crm).run s := by
  by_cases h : op1 = 3#3
  · subst op1
    rw [permit_run _ _ _ el0]
    let t := bumpState 4662 s
    let u := bumpState 4663 t
    have draw : ∃ v, undefined_PSTATEField (nextLabel 4663 t) () u = .ok v u := ⟨_, rfl⟩
    obtain ⟨_, hd⟩ := draw
    have hr : u.regs = s.regs := rfl
    have hs := selectedFull_run op2 crm u (by rwa [hr]) (by rwa [hr]) (by rwa [hr])
    simp only [continuation, ite_true, Prog.run, permitSail, bind_assoc, ArmFull.occLabel,
      hRun.occLabel_run, t, u, hReg.bind_okS, hd, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get]
    exact hs
  · rw [deny_run _ _ _ _ el0 h]
    simp only [continuation, h, ite_false, Prog.run, undefProg, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, sailThrow, PreSail.sailThrow, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw, hRun.occLabel_run]

private def wholeState (s : State) : State := s

source_success_projection_frame checkSystemAccess_frame :
  (fun (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5)
       (dir : BitVec 1) => AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir) using wholeState

private theorem complete_run (op1 op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    bodyFields op2 crm op1 s = (complete op1 op2 crm).run s := by
  unfold bodyFields complete
  simp only [Prog.run, Call.run, SysOp.run, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get]
  cases h : AArch64_CheckSystemAccess 0#2 op1 4#4 crm op2 31#5 0#1 s with
  | error _ _ => rfl
  | ok v t =>
    cases v
    have he := checkSystemAccess_frame 0#2 op1 4#4 crm op2 31#5 0#1 s () t h
    change t = s at he
    subst t
    exact continuation_run op1 op2 crm s el0 h32 h64

private theorem fld_msr_imm (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) :
    fld (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) 5 3 = op2 ∧
    fld (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) 8 4 = crm ∧
    fld (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) 16 3 = op1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(5 + i < 5) by omega, show 5 + i - 5 = i by omega, hi, ↓reduceIte, decide_true,
      Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(8 + i < 5) by omega, show ¬(8 + i - 5 < 3) by omega,
      show 8 + i - 5 - 3 = i by omega, hi, ↓reduceIte, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(16 + i < 5) by omega, show ¬(16 + i - 5 < 3) by omega,
      show ¬(16 + i - 5 - 3 < 4) by omega, show ¬(16 + i - 5 - 3 - 4 < 4) by omega,
      show 16 + i - 5 - 3 - 4 - 4 = i by omega, hi, ↓reduceIte, decide_true, Bool.true_and]

theorem step_msr_imm {real : Type} [Sail.SailReal real]
    (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .msr_imm_aarch64_instrs_system_register_cpsr s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) &&& 0xFFF8F01F#32 = 0xD500401F#32)
    (hne1 : (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) ≠ 0xD500405F#32)
    (hne2 : (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) ≠ 0xD500401F#32) :
    (__DecodeA64 (real := real) pc (6816#13 +++ op1 +++ 4#4 +++ crm +++ op2 +++ 31#5) :
      SailM Unit) s =
      (BtiStep.decodePrefix 703 [] (msrImmBody b op1 op2 crm)).run s := by
  have ⟨h0, h1, h2⟩ := fld_msr_imm op1 crm op2
  rw [decode_msr_imm pc _ s hmask hne1 hne2 ready.seeLt, h0, h1, h2, decode_fields]
  let t : State := { s with regs := Register.SEE.set 703 s.regs }
  change routedBody op1 op2 crm t = (msrImmBody b op1 op2 crm).run t
  cases hr : routingError op1 op2 <;> simp only [routedBody, msrImmBody, hr]
  · exact hEod.eod_bind b (bodyFields op2 crm op1) (complete op1 op2 crm) t hb ready.aarch64
      ready.aa64el0 (complete_run op1 op2 crm t ready.el0 ready.noAArch32Above ready.aa64el0)
  · rfl

end IsaWitness.ModelIface.Decode.MissingSys.MsrImm
