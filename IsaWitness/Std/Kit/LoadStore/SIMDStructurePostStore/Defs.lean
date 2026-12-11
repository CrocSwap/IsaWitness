/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairFrames

@[expose] public section

/-! Exact multiple-structure store with post-index writeback. Derived from SIMDStructurePost.lean. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

def structurePostStoreProg (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5) (rt : Fin 32) : Prog :=
  structureBaseProg [4362, 4363, 4364] false rn true (fun acc base =>
    structureTransfers sz shape false base acc rt 0#64 (structureExitProg rn (some rm) base))

noncomputable def structurePostStoreBodyWith (sz : StructureSize) (shape : StructureShape)
    (rn : BitVec 5) (rt : Fin 32) (finish : BitVec 64 → BitVec 64 → SailM Unit) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 4362) 64
  let seed ← undefined_bitvector_at (← occLabel 4363) sz.bits
  let cursor ← undefined_int_at (← occLabel 4364) ()
  let acc ← CreateAccDescASIMD .MemOp_STORE false true
  let base ← vectorBaseModel rn
  let carried ← sourceStructureTransfers sz shape .MemOp_STORE base acc rt (0#64, seed, cursor)
  finish base carried.1

noncomputable def structurePostStoreBody (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) : SailM Unit :=
  structurePostStoreBodyWith sz shape rn rt (structureExitModel rn (some rm))

noncomputable def structurePostStoreModel (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  structurePostStoreBody sz shape rn rm rt


private noncomputable def rawStorePrefix (datasize : Nat) (elements : Int) (esize : Nat)
    (n : Nat) (rpt selem t : Nat) (k : BitVec 64 → BitVec 64 → SailM Unit) : SailM Unit := do
  let memop := MemOp.MemOp_STORE
  let nontemporal := false
  let tagchecked := true
  (CheckFPAdvSIMDEnabled64 ())
  let address ← (( do (undefined_bitvector_at (← occLabel 4362) 64) ) : SailM (BitVec 64) )
  let rval ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4363)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let tt ← (( do (undefined_int_at (← occLabel 4364) ()) ) : SailM Int )
  let ebytes : Nat := (Sail.Int.toNatChecked ((Int.ediv esize 8)))
  let accdesc ← (( do (CreateAccDescASIMD memop nontemporal tagchecked) ) : SailM AccessDescriptor
    )
  let address ← (( do
    if ((n == 31) : Bool)
    then
      (do
        (CheckSPAlignment ())
        (SP_read ()))
    else
      (do
        (X_read n 64)) ) : SailM (BitVec 64) )
  let offs : (BitVec 64) := (Zeros (n := 64))
  let (offs, rval, tt) ← (( do
    let loop_r_lower : Nat := 0
    let loop_r_upper : Nat := (Sail.Int.toNatChecked ((rpt -i 1)))
    (do
      let mut loop_vars := (offs, rval, tt)
      for r in [loop_r_lower:loop_r_upper:1]i do
        let (offs, rval, tt) := loop_vars
        loop_vars ← do
          let loop_e_lower : Nat := 0
          let loop_e_upper : Int := (elements -i 1)
          (do
            let mut loop_vars_1 := (offs, rval, tt)
            for e in [loop_e_lower:loop_e_upper:1]i do
              let (offs, rval, tt) := loop_vars_1
              loop_vars_1 ← do
                let tt : Int := (Nat.mod (Sail.Int.toNatChecked ((t +i r))) 32)
                let loop_s_lower : Nat := 0
                let loop_s_upper : Nat := (Sail.Int.toNatChecked ((selem -i 1)))
                (do
                  let mut loop_vars_2 := (offs, rval, tt)
                  for s in [loop_s_lower:loop_s_upper:1]i do
                    let (offs, rval, tt) := loop_vars_2
                    loop_vars_2 ← do
                      let tt : Int := tt
                      let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read tt datasize)) ) :
                        SailM (BitVec datasize) )
                      let rval := (w__2 : (BitVec datasize))
                      let tt : Int := tt
                      let rval ← (( do
                        if ((BEq.beq memop MemOp.MemOp_LOAD) : Bool)
                        then
                          (do
                            let w__3 ← (( do
                              ((Sail.BitVec.castWidth ) <$> (Mem_read (address + offs) ebytes
                                accdesc)) ) : SailM (BitVec (esize / 8 * 8)) )
                            let w__4 ← (( do (Elem_set rval e esize (Sail.BitVec.castWidth w__3))
                              ) : SailM (BitVec datasize) )
                            let rval := (w__4 : (BitVec datasize))
                            (V_set tt datasize (Sail.BitVec.castWidth rval))
                            (pure (rval)))
                        else
                          (do
                            let w__5 ← (( do
                              ((Sail.BitVec.castWidth ) <$> (Elem_read rval e esize)) ) : SailM
                              (BitVec ((Sail.Int.toNatChecked ebytes) * 8)) )
                            (Mem_set (address + offs) ebytes accdesc (Sail.BitVec.castWidth w__5))
                            (pure (rval))) ) : SailM (BitVec datasize) )
                      let offs : (BitVec 64) := (BitVec.addInt offs ebytes)
                      let tt : Int := (fmod_int (tt +i 1) 32)
                      (pure ((offs, rval, tt)))
                  (pure loop_vars_2))
            (pure loop_vars_1))
      (pure loop_vars)) ) : SailM ((BitVec 64) × (BitVec datasize) × Int) )
  k address offs

end IsaWitness.Std.LdstKit
