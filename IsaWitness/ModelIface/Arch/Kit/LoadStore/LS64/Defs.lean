/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Arch.Kit.UserView.Liftable

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: FEAT_LS64 (LD64B, ST64B, ST64BV, ST64BV0)

* `checkLS64_eq`: `CheckLDST64BEnabled` at EL0 is its draw (2405), the state-dependent sites
`ls64Sites` of
  `IsInHost` / `EL2Enabled` / `IsHCRXEL2Enabled`, and the trap decision `ls64Trap` to `ls64El`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

omit hMF in
/-- The `EnALS` bits, as "accesses trap". -/
def enALS1 (r : Regs) : Bool := _get_SCTLR_EL1_Type_EnALS (Register.SCTLR_EL1.get r) == 0#1
omit hMF in
def enALS2 (r : Regs) : Bool := _get_SCTLR_EL2_Type_EnALS (Register.SCTLR_EL2.get r) == 0#1
omit hMF in
def enALSx (r : Regs) : Bool := _get_HCRX_EL2_Type_EnALS (Register.HCRX_EL2.get r) == 0#1

omit hMF in
/-- The first decision: the `SCTLR` trap of the EL0 regime. -/
def ls64Trap1 (r : Regs) : Bool := if hostAt r then enALS2 r else enALS1 r
omit hMF in
/-- Whether the `HCRX_EL2` check applies: no `SCTLR` trap, EL2 enabled, not in host. -/
def ls64Hcrx (r : Regs) : Bool := !ls64Trap1 r && el2At r && !hostAt r
omit hMF in
def ls64Trap (r : Regs) : Bool := if ls64Hcrx r then !hcrxAvailable r || enALSx r else ls64Trap1 r
omit hMF in
def ls64El (r : Regs) : BitVec 2 :=
  if ls64Hcrx r then EL2 else if hostAt r then EL2 else if el2At r && hcrTge r then EL2 else EL1

omit hMF in
def ls64Sites (r : Regs) : List Nat :=
  2405 :: hostSites r ++ (if hostAt r then [] else el2Sites r) ++
    (if ls64Trap1 r then [] else el2Sites r ++ (if el2At r then hostSites r else [])) ++
    (if ls64Hcrx r then (if hcrxAvailable r then el2Sites r else []) else [])

omit hMF in
def ls64Iss : BitVec 25 := Sail.BitVec.zeroExtend 0b10#2 25

omit hMF in
/-- The LS64 trap record: `ExceptionSyndrome Exception_LDST64BTrap` with the syndrome `ls64Iss`. -/
def ls64Rec (r : ExceptionRecord) : ExceptionRecord :=
  { { r with exceptype := .Exception_LDST64BTrap, syndrome := 0#25 } with syndrome := ls64Iss }

omit hMF in
/-- `LDST64BTrap el`: the syndrome draws (721, 137, 6), then `AArch64_TakeException` from `PC`. -/
def ls64TrapProg (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s =>
      .exc (.takeException el (ls64Rec (SimdAccess.smTrapRecord seed sp pa)) s.regs._PC 0))
    (fun _ => .done)

omit hMF in
/-- `CreateAccDescLS64`: `NewAccDesc AccessType_GPR` with `pan` and `ls64`, its level the current
  one. -/
def accLS64 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (el : BitVec 2) (ss :
    SecurityState)
    (mp : MPAMinfo) (tr : Bool) : AccessDescriptor :=
  { Mem.accGPR memop false tagchecked D el ss mp tr with ls64 := true }

omit hMF in
/-- The EL0 LS64 descriptor from the draw `D`. -/
def accLS640 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { Mem.accGPR0 memop false false tagchecked D r with ls64 := true }

omit hMF in
/-- `CreateAccDescLS64` at EL0 as a program. -/
def accLS64Prog (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun D =>
    .skip Mem.accSites (.peek (accLS640 memop tagchecked D) k)

omit hMF in
/-- One LD64B iteration, as the model writes it: doubleword `i` of the data, byte-reversed when
big-endian, to
`X[t + i]`. -/
noncomputable def ld64Step (data : BitVec 512) (acctype : AccessType) (t : Nat) (i : Int) (_ :
    BitVec 64) :
    SailM (BitVec 64) := do
  let value : BitVec 64 := Sail.BitVec.castWidth (Sail.BitVec.extractLsb data
    (Sail.Int.toNatChecked ((63 +i (64 *i i)))) (Sail.Int.toNatChecked ((64 *i i))))
  let w ← BigEndian acctype
  let value : BitVec 64 := if w then reverse_endianness value else value
  X_set (t +i i) 64 value
  pure value

omit hMF in
/-- The doubleword LD64B writes to `X[t + i]`. -/
def ld64Val (data : BitVec 512) (i : Nat) (be : Bool) : BitVec 64 :=
  let value : BitVec 64 := Sail.BitVec.castWidth (Sail.BitVec.extractLsb data
    (Sail.Int.toNatChecked ((63 +i (64 *i (i : Int))))) (Sail.Int.toNatChecked ((64 *i (i : Int)))))
  if be then reverse_endianness value else value

omit hMF in
def ld64Lower (data : BitVec 512) (Rt : BitVec 5) (i : Nat) (_ : Unit) (k : Unit → Prog) : Prog :=
  bigEndProg fun be => setX (Rt + BitVec.ofNat 5 i) (ld64Val data i be) (k ())

omit hMF in
/-- `CheckLDST64BEnabled` then `k`: the sites, then the trap or `k`. -/
def ls64Check (k : Prog) : Prog :=
  .skip ls64Sites <| .peek (fun r => (ls64Trap r, ls64El r)) fun p =>
      if p.1 then ls64TrapProg p.2 else k

omit hMF in
/-- LD64B: the enable check, the two overwritten draws (4365, 4366), the LS64 descriptor, the base,
the 64-byte
load, the eight register writes, the SPE tail. -/
def ld64Prog (Rn Rt : BitVec 5) (tc : Bool) : Prog :=
  ls64Check <| .bump 4365 <| .bump 4366 <| accLS64Prog .MemOp_LOAD tc fun acc =>
    baseProg Rn fun addr => .call (fun _ => .mem (.load64B addr acc)) fun data =>
      RangeTransfer.program 8 (ld64Lower data Rt) () fun _ => speTail

/-! ## Reads and effects -/

omit hMF in
def ls64Reads : List Loc := ldstReads ++ [.bBitVec_64 .HCRX_EL2]

/-! ## Effects, over the LS64 lists -/

omit hMF in
def ls64Calls : List CallKind :=
  [.load64B, .store64B, .store64BRet, .takeException, .spAlignmentFault, .branchTargetException]
omit hMF in
def ls64Choices : List Nat := [769, 721, 137, 6, 4985, 4988, 4991, 4993]

omit hMF in
/-- The list-valued effect facts of a program under the LS64 lists. -/
structure FxL (p : Prog) : Prop where
  w : p.Writes ldstWrites
  c : p.Calls ls64Calls
  k : p.ChoiceSites ls64Choices

namespace EodEffectsL

variable {F : Type}

omit hMF in
/-- `EodEffects.effects` over the LS64 lists. -/
noncomputable def effects {f : Form} (D : Bool → F → Prog) (ks : List Nat) (ls : List Loc)
    (hD : ∀ b x, (D b x).Reads ls) (enc : F → BitVec 32) {em ei eo hidx hfl}
    (hfx : ∀ b x, FxL (D b x)) :
    FormEffects (EodCases.spec (f := f) D ks ls hD enc em ei eo hidx hfl) where
  writes := .bInt .SEE :: ldstWrites
  writes_ok := by
    intro c hc real _ x
    have hx := fun b =>
        BtiStep.writes_mono (fun l hl => List.mem_cons_of_mem (Loc.bInt .SEE) hl) (hfx b x).w
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.see_in _) (BtiStep.bumps_writes ks (hx false))
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.see_in _) (BtiStep.bumps_writes ks (hx true))
    cases hc
  calls := ls64Calls
  calls_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_calls ks (hfx false x).c)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_calls ks (hfx true x).c)
    cases hc
  choices := ls64Choices
  choices_ok := by
    intro c hc real _ x
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_choices ks (hfx false x).k)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .setRegs (BtiStep.bumps_choices ks (hfx true x).k)
    cases hc
  raises := true
  raises_ok := fun h => by cases h
  raiseKinds_ok := by intros; exact Prog.raises_all _
  invisible_sub := by simp

end EodEffectsL

end IsaWitness.Std.LdstKit
