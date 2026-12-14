/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDSingleStructure.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace IsaWitness.Std.LdstKit
noncomputable def rawSingleTransfer (datasize esize : Nat) (index : Int) (memop : MemOp)
    (replicate : Bool) (address : BitVec 64) (accdesc : AccessDescriptor) (t : Int)
    (rval : BitVec 128) (element : BitVec esize) : SailM (BitVec 64) :=
  let offs := 0#64
  let selem := 1
  let ebytes := Sail.Int.toNatChecked (Int.ediv esize 8)
  (( do
      if (replicate : Bool)
      then
        (do
          let (element, offs, t) ← (( do
            let loop_s_lower : Nat := 0
            let loop_s_upper : Nat := (Sail.Int.toNatChecked ((selem -i 1)))
            (do
              let mut loop_vars := (element, offs, t)
              for s in (RangeFold.bounds 1) do
                let (element, offs, t) := loop_vars
                loop_vars ← do
                  let w__2 ← (( do
                    ((Sail.BitVec.castWidth ) <$> (Mem_read (address + offs) ebytes accdesc)) ) :
                    SailM (BitVec (esize / 8 * 8)) )
                  let element := ((Sail.BitVec.castWidth w__2) : (BitVec esize))
                  (V_set t datasize
                    (Sail.BitVec.castWidth (BitVec.replicateBits element
                      (Sail.Int.toNatChecked ((Int.ediv datasize esize))))))
                  let offs : (BitVec 64) := (BitVec.addInt offs ebytes)
                  let t : Int := (fmod_int (t +i 1) 32)
                  (pure ((element, offs, t)))
              (pure loop_vars)) ) : SailM ((BitVec esize) × (BitVec 64) × Int) )
          (pure (offs)))
      else
        (do
          let (offs, rval, t) ← (( do
            let loop_s_lower : Nat := 0
            let loop_s_upper : Nat := (Sail.Int.toNatChecked ((selem -i 1)))
            (do
              let mut loop_vars := (offs, rval, t)
              for s in (RangeFold.bounds 1) do
                let (offs, rval, t) := loop_vars
                loop_vars ← do
                  let w__3 ← (( do (V_read t 128) ) : SailM (BitVec 128) )
                  let rval := (w__3 : (BitVec 128))
                  let rval ← (( do
                    if ((BEq.beq memop MemOp.MemOp_LOAD) : Bool)
                    then
                      (do
                        let w__4 ← (( do
                          ((Sail.BitVec.castWidth ) <$> (Mem_read (address + offs) ebytes accdesc))
                              )
                          : SailM (BitVec (esize / 8 * 8)) )
                        let w__5 ← (( do
                          ((Sail.BitVec.castWidth ) <$> (Elem_set rval index esize
                            (Sail.BitVec.castWidth w__4))) ) : SailM (BitVec 128) )
                        let rval := (w__5 : (BitVec 128))
                        (V_set t 128 rval)
                        (pure (rval)))
                    else
                      (do
                        let w__6 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read rval index esize))
                          ) : SailM (BitVec ((Sail.Int.toNatChecked ebytes) * 8)) )
                        (Mem_set (address + offs) ebytes accdesc (Sail.BitVec.castWidth w__6))
                        (pure (rval))) ) : SailM (BitVec 128) )
                  let offs : (BitVec 64) := (BitVec.addInt offs ebytes)
                  let t : Int := (fmod_int (t +i 1) 32)
                  (pure ((offs, rval, t)))
              (pure loop_vars)) ) : SailM ((BitVec 64) × (BitVec 128) × Int) )
          (pure (offs))) ) : SailM (BitVec 64) )

noncomputable def rawPrefix (datasize esize : Nat) (index : Int) (memop : MemOp) (n : Nat)
    (replicate : Bool) (t__arg : Nat) (tagchecked : Bool)
        (finish : BitVec 64 → BitVec 64 → SailM Unit) :
    SailM Unit := do
  let nontemporal := false
  let t : Int := t__arg
  (CheckFPAdvSIMDEnabled64 ())
  let address ← (( do (undefined_bitvector_at (← occLabel 4335) 64) ) : SailM (BitVec 64) )
  let rval ← (( do (undefined_bitvector_at (← occLabel 4336) 128) ) : SailM (BitVec 128) )
  let element ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4337)
      (Sail.Int.toNatChecked (esize)))) ) : SailM (BitVec esize) )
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
  let stride ← rawSingleTransfer datasize esize index memop replicate address accdesc t rval element
  finish address stride

noncomputable def rawFinish (n : Nat) (m : Int) (wback : Bool)
    (address offs : BitVec 64) : SailM Unit := do
  let active ← readReg Register.SPESampleInFlight
  if active then SPESampleSIMDFPLoadStore () else pure ()
  if wback then
    let stride ← (if m != 31 then X_read m 64 else pure offs : SailM (BitVec 64))
    if n == 31 then SP_set (address + stride) else X_set n 64 (address + stride)
  else pure ()

end IsaWitness.Std.LdstKit
