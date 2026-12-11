/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.LdstSegments
public import IsaWitness.Std.Forms.SimdStructure.Decode
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN
public import IsaWitness.Std.Kit.BtiEffects
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs

@[expose] public section

/-! Remaining SIMD single-lane and replicate structure transfer forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.SimdStructure

private abbrev RawSingleExec :=
  Nat → Nat → Int → Int → MemOp → Nat → Bool → Bool → Nat → Nat → Bool → Bool → SailM Unit

namespace SingleStructureRest

noncomputable def rangedEffects {F : Type} {f : Form} (E : BtiStep.ExecSpec F)
    (ks : List Nat) (enc : F → BitVec 32) {em ei eo floor hidx hfl}
    (ws : List Loc) (hw : ∀ x, (E.prog x).Writes ws)
    (cs : List CallKind) (hc : ∀ x, (E.prog x).Calls cs)
    (chs : List Nat) (hch : ∀ x, (E.prog x).ChoiceSites chs) :
    FormEffects (RangedBtiStep.spec (f := f) E ks enc em ei eo floor hidx hfl) where
  writes := .bInt .SEE :: ws
  writes_ok := by
    intro c member real _ x
    have hx := BtiStep.writes_mono (fun _ hl => List.mem_cons_of_mem (.bInt .SEE) hl) (hw x)
    change c ∈ BtiStep.cases E f.seeIndex ks at member
    rcases BtiStep.mem_cases member with rfl | rfl
    · exact .setRegs (BtiStep.see_in ws) (BtiStep.bumps_writes ks hx)
    · exact .setRegs (BtiStep.see_in ws) (BtiStep.bumps_writes ks (.test (.call fun _ => hx) hx))
  calls := .branchTargetException :: cs
  calls_ok := by
    intro c member real _ x
    have hx := BtiStep.calls_mono (fun _ hk => List.mem_cons_of_mem CallKind.branchTargetException hk) (hc x)
    change c ∈ BtiStep.cases E f.seeIndex ks at member
    rcases BtiStep.mem_cases member with rfl | rfl
    · exact .setRegs (BtiStep.bumps_calls ks hx)
    · exact .setRegs (BtiStep.bumps_calls ks (.test (.call (fun _ => List.mem_cons_self) fun _ => hx) hx))
  choices := chs
  choices_ok := by
    intro c member real _ x
    change c ∈ BtiStep.cases E f.seeIndex ks at member
    rcases BtiStep.mem_cases member with rfl | rfl
    · exact .setRegs (BtiStep.bumps_choices ks (hch x))
    · exact .setRegs (BtiStep.bumps_choices ks (.test (.call fun _ => hch x) (hch x)))
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

end SingleStructureRest

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

private theorem scale00 : ((Sail.BitVec.extractLsb (0#2 +++ 0#1) 2 1).toNat : Int) = 0 := rfl
private theorem scale01 : ((Sail.BitVec.extractLsb (1#2 +++ 0#1) 2 1).toNat : Int) = 1 := rfl
private theorem scale02 : ((Sail.BitVec.extractLsb (2#2 +++ 0#1) 2 1).toNat : Int) = 2 := rfl
private theorem scale03 : ((Sail.BitVec.extractLsb (3#2 +++ 0#1) 2 1).toNat : Int) = 3 := rfl
private theorem scale10 : ((Sail.BitVec.extractLsb (0#2 +++ 1#1) 2 1).toNat : Int) = 0 := rfl
private theorem scale11 : ((Sail.BitVec.extractLsb (1#2 +++ 1#1) 2 1).toNat : Int) = 1 := rfl
private theorem scale12 : ((Sail.BitVec.extractLsb (2#2 +++ 1#1) 2 1).toNat : Int) = 2 := rfl
private theorem scale13 : ((Sail.BitVec.extractLsb (3#2 +++ 1#1) 2 1).toNat : Int) = 3 := rfl

private theorem elementWidth0 : _shl_int_general 8 0 = 8 := by decide +kernel
private theorem elementWidth1 : _shl_int_general 8 1 = 16 := by decide +kernel
private theorem elementWidth2 : _shl_int_general 8 2 = 32 := by decide +kernel
private theorem elementWidth3 : _shl_int_general 8 3 = 64 := by decide +kernel

private noncomputable def sourceDecodeBase (exec : RawSingleExec) (site : Nat) (assertLocation : String) (Rt Rn : BitVec 5)
    (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (o2 : BitVec 1) (R L Q : BitVec 1) : SailM Unit := do
  let t : Int := (BitVec.toNat Rt)
  let n : Int := (BitVec.toNat Rn)
  let m ← (( do (__UNKNOWN_integer ()) ) : SailM Int )
  let wback : Bool := false
  let nontemporal : Bool := false
  let tagchecked : Bool := (wback || (n != 31))
  let init_scale : Int := (BitVec.toNat (Sail.BitVec.extractLsb opcode 2 1))
  let scale : Int := init_scale
  let selem : Int :=
    ((BitVec.toNat ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access opcode 0)])) +++ R)) +i 1)
  let replicate : Bool := false
  let index ← (( do (undefined_int_at (← occLabel site) ()) ) : SailM Int )
  let (index, replicate, scale) ← (( do
    match scale with
    | 3 =>
      (do
        let (replicate, scale) ← (( do
          if (((L == 0#1) || (S == 1#1)) : Bool)
          then
            (do
              (__ArmCertEndOfDecode ())
              sailThrow (.Error_Undefined ()))
          else
            (let scale : Int := (BitVec.toNat size)
            let replicate : Bool := true
            (pure ((replicate, scale)))) ) : SailM (Bool × Int) )
        (pure ((index, replicate, scale))))
    | 0 =>
      (let index : Int := (BitVec.toNat ((Q +++ S) +++ size))
      (pure ((index, replicate, scale))))
    | 1 =>
      (do
        let index ← (( do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 0)])) == 1#1) : Bool)
          then
            (do
              (__ArmCertEndOfDecode ())
              sailThrow (.Error_Undefined ()))
          else
            (let index : Int :=
              (BitVec.toNat
                ((Q +++ S) +++ (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 1)]))))
            (pure (index))) ) : SailM Int )
        (pure ((index, replicate, scale))))
    | 2 =>
      (do
        let (index, scale) ← (( do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 1)])) == 1#1) : Bool)
          then
            (do
              (__ArmCertEndOfDecode ())
              sailThrow (.Error_Undefined ()))
          else
            (do
              if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 0)])) == 0#1) : Bool)
              then
                (let index : Int := (BitVec.toNat (Q +++ S))
                (pure ((index, scale))))
              else
                (do
                  if ((S == 1#1) : Bool)
                  then
                    (do
                      (__ArmCertEndOfDecode ())
                      sailThrow (.Error_Undefined ()))
                  else
                    (let index : Int := (BitVec.toNat Q)
                    let scale : Int := 3
                    (pure ((index, scale)))))) ) : SailM (Int × Int) )
        (pure ((index, replicate, scale))))
    | _ => (pure ((index, replicate, scale))) ) : SailM (Int × Bool × Int) )
  let scale : Int := scale
  let index : Int := index
  let memop : MemOp :=
    if ((L == 1#1) : Bool)
    then MemOp.MemOp_LOAD
    else MemOp.MemOp_STORE
  let datasize : Int :=
    if ((Q == 1#1) : Bool)
    then 128
    else 64
  let esize : Int := (_shl_int_general 8 scale)
  ArmFull.assert ((((esize == 8) || (esize == 16)) || (esize == 32)) || (esize == 64)) assertLocation
  (__ArmCertEndOfDecode ())
  (exec (Sail.Int.toNatChecked (datasize))
    (Sail.Int.toNatChecked (esize)) index m memop (Sail.Int.toNatChecked (n)) nontemporal replicate
    (Sail.Int.toNatChecked (selem)) (Sail.Int.toNatChecked (t)) tagchecked wback)

private noncomputable def sourceDecodePost (exec : RawSingleExec) (site : Nat) (assertLocation : String) (Rt Rn : BitVec 5)
    (size : BitVec 2) (S : BitVec 1) (opcode : BitVec 3) (Rm : BitVec 5) (R L Q : BitVec 1) : SailM Unit := do
  let t : Int := (BitVec.toNat Rt)
  let n : Int := (BitVec.toNat Rn)
  let m : Int := (BitVec.toNat Rm)
  let wback : Bool := true
  let nontemporal : Bool := false
  let tagchecked : Bool := (wback || (n != 31))
  let init_scale : Int := (BitVec.toNat (Sail.BitVec.extractLsb opcode 2 1))
  let scale : Int := init_scale
  let selem : Int :=
    ((BitVec.toNat ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access opcode 0)])) +++ R)) +i 1)
  let replicate : Bool := false
  let index ← (( do (undefined_int_at (← occLabel site) ()) ) : SailM Int )
  let (index, replicate, scale) ← (( do
    match scale with
    | 3 =>
      (do
        let (replicate, scale) ← (( do
          if (((L == 0#1) || (S == 1#1)) : Bool)
          then
            (do
              (__ArmCertEndOfDecode ())
              sailThrow (.Error_Undefined ()))
          else
            (let scale : Int := (BitVec.toNat size)
            let replicate : Bool := true
            (pure ((replicate, scale)))) ) : SailM (Bool × Int) )
        (pure ((index, replicate, scale))))
    | 0 =>
      (let index : Int := (BitVec.toNat ((Q +++ S) +++ size))
      (pure ((index, replicate, scale))))
    | 1 =>
      (do
        let index ← (( do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 0)])) == 1#1) : Bool)
          then
            (do
              (__ArmCertEndOfDecode ())
              sailThrow (.Error_Undefined ()))
          else
            (let index : Int :=
              (BitVec.toNat
                ((Q +++ S) +++ (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 1)]))))
            (pure (index))) ) : SailM Int )
        (pure ((index, replicate, scale))))
    | 2 =>
      (do
        let (index, scale) ← (( do
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 1)])) == 1#1) : Bool)
          then
            (do
              (__ArmCertEndOfDecode ())
              sailThrow (.Error_Undefined ()))
          else
            (do
              if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access size 0)])) == 0#1) : Bool)
              then
                (let index : Int := (BitVec.toNat (Q +++ S))
                (pure ((index, scale))))
              else
                (do
                  if ((S == 1#1) : Bool)
                  then
                    (do
                      (__ArmCertEndOfDecode ())
                      sailThrow (.Error_Undefined ()))
                  else
                    (let index : Int := (BitVec.toNat Q)
                    let scale : Int := 3
                    (pure ((index, scale)))))) ) : SailM (Int × Int) )
        (pure ((index, replicate, scale))))
    | _ => (pure ((index, replicate, scale))) ) : SailM (Int × Bool × Int) )
  let scale : Int := scale
  let index : Int := index
  let memop : MemOp :=
    if ((L == 1#1) : Bool)
    then MemOp.MemOp_LOAD
    else MemOp.MemOp_STORE
  let datasize : Int :=
    if ((Q == 1#1) : Bool)
    then 128
    else 64
  let esize : Int := (_shl_int_general 8 scale)
  ArmFull.assert ((((esize == 8) || (esize == 16)) || (esize == 32)) || (esize == 64)) assertLocation
  (__ArmCertEndOfDecode ())
  (exec (Sail.Int.toNatChecked (datasize))
    (Sail.Int.toNatChecked (esize)) index m memop (Sail.Int.toNatChecked (n)) nontemporal replicate
    (Sail.Int.toNatChecked (selem)) (Sail.Int.toNatChecked (t)) tagchecked wback)
























end IsaWitness.Std.Forms.SimdStructure
