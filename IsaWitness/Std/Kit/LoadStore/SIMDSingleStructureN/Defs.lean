/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public import IsaWitness.Std.Kit.RangedBtiStep

public section

/-! Exact multi-element (`selem ≥ 1`) single-structure ASIMD load/store lowering. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.LdstKit

@[expose]
def nextVectorReg (rt : Fin 32) : Fin 32 :=
  ⟨(rt.val + 1) % 32, Nat.mod_lt _ (by decide)⟩

@[expose]
def repeatedLaneN (sz : StructureSize) (v : BitVec sz.lane.bits) : BitVec sz.bits :=
  Sail.BitVec.castWidth (BitVec.replicateBits v sz.elements)

@[expose]
def replicateProgN (sz : StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .call (fun _ => .mem (.read addr sz.lane.bytes acc)) fun lane =>
    (SimdReg.writeV rt (fun _ => repeatedLaneN sz lane)).thenProg next

noncomputable def replicateStepModel (sz : StructureSize) (base : BitVec 64)
    (acc : AccessDescriptor) (_ : Int) (st : BitVec sz.lane.bits × BitVec 64 × Int) :
    SailM (BitVec sz.lane.bits × BitVec 64 × Int) := do
  let (_, offs, t) := st
  let w__2 ← (Sail.BitVec.castWidth <$> Mem_read (base + offs) (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8)) acc :
    SailM (BitVec (sz.lane.bits / 8 * 8)))
  let element : BitVec sz.lane.bits := Sail.BitVec.castWidth w__2
  V_set t sz.bits
    (Sail.BitVec.castWidth (BitVec.replicateBits element
      (Sail.Int.toNatChecked (Int.ediv sz.bits sz.lane.bits))))
  let offs : BitVec 64 := BitVec.addInt offs (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8))
  let t : Int := fmod_int (t + 1) 32
  pure (element, offs, t)

noncomputable def laneStepModel (width : StructureLaneSize) (load : Bool) (index : Int)
    (base : BitVec 64) (acc : AccessDescriptor) (_ : Int)
    (st : BitVec 64 × BitVec 128 × Int) : SailM (BitVec 64 × BitVec 128 × Int) := do
  let (offs, rval, t) := st
  let w__3 ← V_read t 128
  let rval : BitVec 128 := w__3
  let rval ←
    if BEq.beq (structureOp load) MemOp.MemOp_LOAD then do
      let w__4 ← (Sail.BitVec.castWidth <$> Mem_read (base + offs) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc :
        SailM (BitVec (width.bits / 8 * 8)))
      let w__5 ← (Sail.BitVec.castWidth <$> Elem_set rval index width.bits (Sail.BitVec.castWidth w__4) :
        SailM (BitVec 128))
      let rval : BitVec 128 := w__5
      V_set t 128 rval
      pure rval
    else do
      let w__6 ← (Sail.BitVec.castWidth <$> Elem_read rval index width.bits :
        SailM (BitVec (Sail.Int.toNatChecked (Sail.Int.toNatChecked (Int.ediv width.bits 8)) * 8)))
      Mem_set (base + offs) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc (Sail.BitVec.castWidth w__6)
      pure rval
  let offs : BitVec 64 := BitVec.addInt offs (Sail.Int.toNatChecked (Int.ediv width.bits 8))
  let t : Int := fmod_int (t + 1) 32
  pure (offs, rval, t)

@[expose]
def replicateStepProg (sz : StructureSize) (base : BitVec 64) (acc : AccessDescriptor)
    (_ : Nat) (st : BitVec 64 × Fin 32) (next : BitVec 64 × Fin 32 → Prog) : Prog :=
  replicateProgN sz st.2 (base + st.1) acc (next (BitVec.addInt st.1 sz.lane.bytes, nextVectorReg st.2))

@[expose]
def laneStepProg (width : StructureLaneSize) (load : Bool) (index : Nat)
    (base : BitVec 64) (acc : AccessDescriptor)
    (_ : Nat) (st : BitVec 64 × Fin 32) (next : BitVec 64 × Fin 32 → Prog) : Prog :=
  let full : StructureSize := ⟨true, width⟩
  let rest := next (BitVec.addInt st.1 width.bytes, nextVectorReg st.2)
  if load then loadStructureLane full index st.2 (base + st.1) acc rest
  else storeStructureLane full index st.2 (base + st.1) acc rest

@[expose]
def transferLoopProg (selem : Nat) (load : Bool) (format : SingleStructureFormat load) (rt : Fin 32)
    (base : BitVec 64) (acc : AccessDescriptor) (finish : BitVec 64 → Prog) : Prog :=
  match format with
  | .lane width index =>
    RangeTransfer.program selem (laneStepProg width load index.val base acc) (0#64, rt) (fun st => finish st.1)
  | .replicate sz =>
    RangeTransfer.program selem (replicateStepProg sz base acc) (0#64, rt) (fun st => finish st.1)

def formatLaneN {load : Bool} (f : SingleStructureFormat load) : StructureLaneSize :=
  match f with | .lane width _ => width | .replicate sz => sz.lane

noncomputable def transferLoopModel (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor)
    (seed : BitVec 128) (element : BitVec (formatLaneN format).bits) :
    SailM (BitVec 64) :=
  match format with
  | .lane width index => do
    let (offs, _, _) ← RangeTransfer.model selem (laneStepModel width load index.val base acc) (0#64, seed, rt.val)
    pure offs
  | .replicate sz => do
    let (_, offs, _) ← RangeTransfer.model selem (replicateStepModel sz base acc) (element, 0#64, rt.val)
    pure offs

@[expose]
def singleStructureNProg (selem : Nat) (load : Bool) (format : SingleStructureFormat load) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) : Prog :=
  structureBaseProg [4335, 4336, 4337] load rn (structureTag rn post) (fun acc base =>
    transferLoopProg selem load format rt base acc (structureExitProg rn post base))

noncomputable def singleBodyN (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 4335) 64
  let rval ← undefined_bitvector_at (← occLabel 4336) 128
  let element ← undefined_bitvector_at (← occLabel 4337) (formatLaneN format).bits
  let acc ← CreateAccDescASIMD (structureOp load) false (structureTag rn post)
  let base ← vectorBaseModel rn
  let stride ← transferLoopModel selem load format rt base acc rval element
  structureExitModel rn post base stride

noncomputable def singleStructureNModel (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  singleBodyN selem load format rn post rt

private noncomputable def rawFinishN (n : Nat) (m : Int) (wback : Bool)
    (address offs : BitVec 64) : SailM Unit := do
  let active ← readReg Register.SPESampleInFlight
  if active then SPESampleSIMDFPLoadStore () else pure ()
  if wback then
    let stride ← (if m != 31 then X_read m 64 else pure offs : SailM (BitVec 64))
    if n == 31 then SP_set (address + stride) else X_set n 64 (address + stride)
  else pure ()

@[expose]
noncomputable def singleRawNModel (selem : Nat) (quad load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) (unused ignoredIndex : Int) : SailM Unit :=
  let m := post.elim unused (fun rm => (rm.toNat : Int))
  let tagged := structureTag rn post
  match format with
  | .lane width index =>
    let sz : StructureSize := ⟨quad, width⟩
    execute_aarch64_instrs_memory_vector_single_no_wb sz.bits width.bits index.val m (structureOp load)
      rn.toNat false false selem rt.val tagged post.isSome
  | .replicate sz =>
    execute_aarch64_instrs_memory_vector_single_no_wb sz.bits sz.lane.bits ignoredIndex m
      (structureOp load) rn.toNat false true selem rt.val tagged post.isSome

private noncomputable def rawPrefixN (selem : Nat) (datasize esize : Nat) (index : Int) (memop : MemOp)
    (n : Nat) (replicate : Bool) (t__arg : Nat) (tagchecked : Bool)
    (finish : BitVec 64 → BitVec 64 → SailM Unit) : SailM Unit := do
  let nontemporal := false
  let t : Int := t__arg
  (CheckFPAdvSIMDEnabled64 ())
  let address ← (( do (undefined_bitvector_at (← occLabel 4335) 64) ) : SailM (BitVec 64) )
  let rval ← (( do (undefined_bitvector_at (← occLabel 4336) 128) ) : SailM (BitVec 128) )
  let element ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4337)
      (Sail.Int.toNatChecked (esize)))) ) : SailM (BitVec esize) )
  let ebytes : Nat := (Sail.Int.toNatChecked ((Int.ediv esize 8)))
  let accdesc ← (( do (CreateAccDescASIMD memop nontemporal tagchecked) ) : SailM AccessDescriptor)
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
  let offs ← (( do
    if (replicate : Bool)
    then
      (do
        let (element, offs, t) ← (( do
          let loop_s_lower : Nat := 0
          let loop_s_upper : Nat := (Sail.Int.toNatChecked ((selem -i 1)))
          (do
            let mut loop_vars := (element, offs, t)
            for s in [loop_s_lower:loop_s_upper:1]i do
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
            for s in [loop_s_lower:loop_s_upper:1]i do
              let (offs, rval, t) := loop_vars
              loop_vars ← do
                let w__3 ← (( do (V_read t 128) ) : SailM (BitVec 128) )
                let rval := (w__3 : (BitVec 128))
                let rval ← (( do
                  if ((BEq.beq memop MemOp.MemOp_LOAD) : Bool)
                  then
                    (do
                      let w__4 ← (( do
                        ((Sail.BitVec.castWidth ) <$> (Mem_read (address + offs) ebytes accdesc)) )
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
  finish address offs

end IsaWitness.Std.LdstKit
