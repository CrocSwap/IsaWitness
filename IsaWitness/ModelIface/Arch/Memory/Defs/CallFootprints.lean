/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames
public import IsaWitness.ModelIface.Arch.Memory.Defs.LS64Footprints
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Proved `CallFootprint`s for Memory, Atomic, Exclusive, and Alignment-Abort `CallKind`s

Unconditional whole-run (`ok` and `error` via `resultState`) register write-frames
(`Schema.CallFootprint`)
for: `read`, `readP`, `write`, `writeP`, `writePO`, `atomic`, `setExclusive`, `exclusivePass`, and
`alignmentAbort`. Every architectural configuration/translation/ID/TLS/MPAM register is outside
`memCallWrites`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore IsaWitness.Std.Mem.CallFootprintFrames
set_option autoImplicit false

open IsaWitness.Std.Mem.CallFootprintExtraFrames
namespace IsaWitness.Std.Mem.CallFootprints

omit hMF in
def readFootprint : CallFootprint .read where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | read va size acc =>
        have hp := memReadP_outside va size acc false
        unfold Mem_read__1 at hp
        change Agree [l] s.regs (resultState (Mem_read va size acc s)).regs
        unfold Mem_read
        cases ha : (size == 1 || size == 2 || size == 4 || size == 8 || size == 16)
        · simp only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ↓reduceIte,
            bind, EStateM.bind, resultState]
          intro l' hl'; simp only [List.mem_singleton] at hl'; subst l'
          exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs
        · simp only [ha, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind] at hp ⊢
          exact agree_of_outside hp s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def readPFootprint : CallFootprint .readP where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | readP va size acc p =>
        exact agree_of_outside (memReadP_outside va size acc p) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def writeFootprint : CallFootprint .write where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | write va size acc v =>
        change Agree [l] s.regs (resultState (Mem_set va size acc v s)).regs
        unfold Mem_set
        exact agree_of_outside (memSet2_outside va size acc false false _) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def writePFootprint : CallFootprint .writeP where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | writeP va size acc p v =>
        change Agree [l] s.regs (resultState (Mem_set__1 va size acc p v s)).regs
        unfold Mem_set__1
        exact agree_of_outside (memSet2_outside va size acc p false _) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def writePOFootprint : CallFootprint .writePO where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | writePO va size acc p hi v =>
        exact agree_of_outside (memSet2_outside va size acc p hi v) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def atomicFootprint : CallFootprint .atomic where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | atomic va cmp op acc =>
        exact agree_of_outside (memAtomic_outside _ va cmp op acc) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def setExclusiveFootprint : CallFootprint .setExclusive where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | setExclusive va size =>
        exact agree_of_outside (setExclusive_outside va size) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def exclusivePassFootprint : CallFootprint .exclusivePass where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | mem m =>
      cases m with
      | exclusivePass va size =>
        exact agree_of_outside (exclusivePass_outside va size) s l hl
      | _ => cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def alignmentAbortFootprint : CallFootprint .alignmentAbort where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | alignmentAbort va acc =>
        exact agree_of_outside (alignmentAbort_outside va acc) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk


/-! ## Pure (`ws := []`), Exception-shaped (9), Profiling, and Pointer-Auth `CallFootprint`s (F2) -/

omit hMF in
def barrierFootprint : CallFootprint .barrier where
  ws := []
  frames := by
    intro α c hk s l _
    cases c with
    | barrier b =>
      intro l' hl'
      simp only [List.mem_singleton] at hl'; subst l'
      exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs
    | mem m => cases m <;> cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def barrierExtFootprint : CallFootprint .barrierExt where
  ws := []
  frames := by
    intro α c hk s l _
    cases c with
    | barrierExt b =>
      intro l' hl'
      simp only [List.mem_singleton] at hl'; subst l'
      exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs
    | mem m => cases m <;> cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def defectFootprint (d : ModelDefect) : CallFootprint (.defect d) where
  ws := []
  frames := by
    intro α c hk s l _
    cases c with
    | defect d' =>
      intro l' hl'
      simp only [List.mem_singleton] at hl'; subst l'
      exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs
    | mem m => cases m <;> cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def callSupervisorFootprint : CallFootprint .callSupervisor where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | callSupervisor imm => exact agree_of_outside (callSupervisor_outside imm) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def softwareBreakpointFootprint : CallFootprint .softwareBreakpoint where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | softwareBreakpoint imm => exact agree_of_outside (softwareBreakpoint_outside imm) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def spAlignmentFaultFootprint : CallFootprint .spAlignmentFault where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | spAlignmentFault => exact agree_of_outside (spAlignmentFault_outside ()) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def branchTargetExceptionFootprint : CallFootprint .branchTargetException where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | branchTargetException va => exact agree_of_outside (branchTargetException_outside va) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def undefinedFaultFootprint : CallFootprint .undefinedFault where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | undefinedFault => exact agree_of_outside (undefinedFault_outside ()) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def systemAccessTrapFootprint : CallFootprint .systemAccessTrap where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | systemAccessTrap el ec => exact agree_of_outside (systemAccessTrap_outside el ec) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def fpAccessTrapFootprint : CallFootprint .fpAccessTrap where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | fpAccessTrap el => exact agree_of_outside (fpAccessTrap_outside el) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def takeExceptionFootprint : CallFootprint .takeException where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | takeException el rec ret off =>
          exact agree_of_outside (takeException_outside el rec ret off) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def checkSupervisorTrapFootprint : CallFootprint .checkSupervisorTrap where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | exc e =>
      cases e with
      | checkSupervisorTrap imm => exact agree_of_outside (checkSupervisorTrap_outside imm) s l hl
      | _ => cases hk
    | mem m => cases m <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def profileFootprint : CallFootprint .profile where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | profile op =>
      cases op with
      | speBranch t bt c tk => exact agree_of_outside (speBranch_outside t bt c tk) s l hl
      | brbeBranch bt c t => exact agree_of_outside (brbeBranch_outside bt c t) s l hl
      | speSampleExtendedLoadStore ar ex at' b =>
          exact agree_of_outside (speSampleExt_outside ar ex at' b) s l hl
      | speSetDataVA va => exact agree_of_outside (speSetDataVA_outside va) s l hl
      | pmuEvent ev => exact agree_of_outside (pmuEvent_outside ev) s l hl
      | speOnIsb pc =>
        change Agree [l] s.regs (resultState ((ProfOp.speOnIsb pc).run s)).regs
        rw [ProfOp.run_speOnIsb]
        exact agree_of_outside (speBranch_outside (BitVec.addInt pc 4) .BranchType_DIR false false)
            s l hl
    | mem m => cases m <;> cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def pacFootprint : CallFootprint .pac where
  ws := memCallWrites
  frames := by
    intro α c hk s l hl
    cases c with
    | pac op =>
      cases op with
      | add k p m =>
        cases k with
        | ia => exact agree_of_outside (addPACIA_outside p m) s l hl
        | ib => exact agree_of_outside (addPACIB_outside p m) s l hl
        | da => exact agree_of_outside (addPACDA_outside p m) s l hl
        | db => exact agree_of_outside (addPACDB_outside p m) s l hl
      | auth k p m comb =>
        cases k with
        | ia => exact agree_of_outside (authIA_outside p m comb) s l hl
        | ib => exact agree_of_outside (authIB_outside p m comb) s l hl
        | da => exact agree_of_outside (authDA_outside p m comb) s l hl
        | db => exact agree_of_outside (authDB_outside p m comb) s l hl
      | addGeneric x y => exact agree_of_outside (addPACGA_outside x y) s l hl
      | strip p d => exact agree_of_outside (strip_outside p d) s l hl
    | mem m => cases m <;> cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
def queryFootprint : CallFootprint .query where
  ws := []
  frames := by
    intro α c hk s l _
    cases c with
    | query q =>
      intro l' hl'
      simp only [List.mem_singleton] at hl'
      subst l'
      change l.copy s.regs (resultState (q.run s)).regs = (resultState (q.run s)).regs
      rw [q.frame s]
      exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs
    | mem m => cases m <;> cases hk
    | exc e => cases e <;> cases hk
    | sys op => cases op <;> cases hk
    | userSys op => cases op <;> cases hk
    | _ => cases hk

omit hMF in
/-- Lookup table for registered memory / atomic / exclusive / alignment-abort `CallFootprint`s. -/
def callFootprint? : (k : CallKind) → Option (CallFootprint k)
  | .read => some readFootprint
  | .readP => some readPFootprint
  | .write => some writeFootprint
  | .writeP => some writePFootprint
  | .writePO => some writePOFootprint
  | .atomic => some atomicFootprint
  | .setExclusive => some setExclusiveFootprint
  | .exclusivePass => some exclusivePassFootprint
  | .alignmentAbort => some alignmentAbortFootprint
  | .load64B => some LS64Footprints.load64BFootprint
  | .store64B => some LS64Footprints.store64BFootprint
  | .store64BRet => some LS64Footprints.store64BRetFootprint
  | .barrier => some barrierFootprint
  | .barrierExt => some barrierExtFootprint
  | .defect d => some (defectFootprint d)
  | .callSupervisor => some callSupervisorFootprint
  | .softwareBreakpoint => some softwareBreakpointFootprint
  | .spAlignmentFault => some spAlignmentFaultFootprint
  | .branchTargetException => some branchTargetExceptionFootprint
  | .undefinedFault => some undefinedFaultFootprint
  | .systemAccessTrap => some systemAccessTrapFootprint
  | .fpAccessTrap => some fpAccessTrapFootprint
  | .takeException => some takeExceptionFootprint
  | .checkSupervisorTrap => some checkSupervisorTrapFootprint
  | .profile => some profileFootprint
  | .pac => some pacFootprint
  | .query => some queryFootprint
  -- Pending: .userSys blocked on unconstrained SysRow.key in UserSysOp.keyed (reported to boss
  -- 77bf):
  | .sys => none
  | _ => none



end IsaWitness.Std.Mem.CallFootprints
