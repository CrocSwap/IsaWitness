/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.LoadSingleRaw` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof
set_option autoImplicit false
def readSinglePhysical (memaddrdesc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (aligned ispair atomic : Bool)
    (memstatus : PhysMemRetStatus) (value_name : BitVec (size * 8)) :
    SailM (BitVec (size * 8)) := do
  if (atomic : Bool)
  then
    (do
      let w__16 ← (( do
        ((fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1))) <$> (PhysMemRead memaddrdesc size
          accdesc none)) ) : SailM (PhysMemRetStatus × (BitVec (8 * size))) )
      let (tup__0, tup__1) := (w__16 : (PhysMemRetStatus × (BitVec (8 * size))))
      let memstatus : PhysMemRetStatus := tup__0
      let value_name : (BitVec (size * 8)) := (Sail.BitVec.castWidth tup__1)
      if ((IsFault__2 memstatus) : Bool)
      then
        (do
          (HandleExternalReadAbort memstatus memaddrdesc size accdesc))
      else (pure (()))
      (pure (value_name)))
  else
    (do
      if ((aligned && ispair) : Bool)
      then
        (do
          ArmFull.assert ((size == 8) || (size == 16))
              "sail-inputs/03-v8_base.sail:28041.37-28041.38"
          let halfsize : Nat := (Sail.Int.toNatChecked ((Int.ediv size 2)))
          let highhalf ← (( do
            ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1634)
              (Sail.Int.toNatChecked ((halfsize *i 8))))) ) : SailM
            (BitVec ((Sail.Int.toNatChecked halfsize) * 8)) )
          let lowhalf ← (( do
            ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 1635)
              (Sail.Int.toNatChecked ((halfsize *i 8))))) ) : SailM
            (BitVec ((Sail.Int.toNatChecked halfsize) * 8)) )
          let w__17 ← (( do
            ((fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1))) <$> (PhysMemRead memaddrdesc
              halfsize accdesc none)) ) : SailM
            (PhysMemRetStatus × (BitVec (8 * (Sail.Int.toNatChecked halfsize)))) )
          let (tup__0, tup__1) :=
            (w__17 : (PhysMemRetStatus × (BitVec (8 * (Sail.Int.toNatChecked halfsize)))))
          let memstatus : PhysMemRetStatus := tup__0
          let lowhalf : (BitVec ((Sail.Int.toNatChecked halfsize) * 8)) :=
            (Sail.BitVec.castWidth tup__1)
          if ((IsFault__2 memstatus) : Bool)
          then
            (do
              (HandleExternalReadAbort memstatus memaddrdesc halfsize accdesc))
          else (pure (()))
          let memaddrdesc : AddressDescriptor :=
            { memaddrdesc with paddress := { memaddrdesc.paddress with address := (BitVec.addInt
                  memaddrdesc.paddress.address halfsize) } }
          let w__18 ← (( do
            ((fun (x0, x1) => (x0, (Sail.BitVec.castWidth x1))) <$> (PhysMemRead memaddrdesc
              halfsize accdesc none)) ) : SailM
            (PhysMemRetStatus × (BitVec (8 * (Sail.Int.toNatChecked halfsize)))) )
          let (tup__0, tup__1) :=
            (w__18 : (PhysMemRetStatus × (BitVec (8 * (Sail.Int.toNatChecked halfsize)))))
          let memstatus : PhysMemRetStatus := tup__0
          let highhalf : (BitVec ((Sail.Int.toNatChecked halfsize) * 8)) :=
            (Sail.BitVec.castWidth tup__1)
          if ((IsFault__2 memstatus) : Bool)
          then
            (do
              (HandleExternalReadAbort memstatus memaddrdesc halfsize accdesc))
          else (pure (()))
          let value_name : (BitVec (size * 8)) := (Sail.BitVec.castWidth (highhalf +++ lowhalf))
          (pure (value_name)))
      else
        (do
          let (memaddrdesc, memstatus, value_name) ← (( do
            let loop_i_lower : Nat := 0
            let loop_i_upper : Nat := (Sail.Int.toNatChecked ((size -i 1)))
            (do
              let mut loop_vars := (memaddrdesc, memstatus, value_name)
              for i in [loop_i_lower:loop_i_upper:1]i do
                let (memaddrdesc, memstatus, value_name) := loop_vars
                loop_vars ← do
                  let w__19 ← (( do (PhysMemRead memaddrdesc 1 accdesc none) ) : SailM
                    (PhysMemRetStatus × (BitVec (8 * 1))) )
                  let (tup__0, tup__1) := (w__19 : (PhysMemRetStatus × (BitVec (8 * 1))))
                  let memstatus : PhysMemRetStatus := tup__0
                  let value_name : (BitVec (size * 8)) :=
                    (Sail.BitVec.updateSubrange value_name (Sail.Int.toNatChecked (((8 *i i) +i 7)))
                      (Sail.Int.toNatChecked ((8 *i i))) (Sail.BitVec.castWidth tup__1))
                  if ((IsFault__2 memstatus) : Bool)
                  then
                    (do
                      (HandleExternalReadAbort memstatus memaddrdesc 1 accdesc))
                  else (pure (()))
                  let memaddrdesc : AddressDescriptor :=
                    { memaddrdesc with paddress :=
                                         { memaddrdesc.paddress with address := (BitVec.addInt
                          memaddrdesc.paddress.address 1) } }
                  (pure ((memaddrdesc, memstatus, value_name)))
              (pure loop_vars)) ) : SailM
            (AddressDescriptor × PhysMemRetStatus × (BitVec (size * 8))) )
          (pure (value_name))))

end IsaWitness.Std.Mem.Store
