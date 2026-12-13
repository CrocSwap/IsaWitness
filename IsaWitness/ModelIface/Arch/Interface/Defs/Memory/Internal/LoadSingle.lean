/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Internal.LoadSingle` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std
set_option autoImplicit false
/-- The physical part of one translated MemSingle access. -/
def transferRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (aligned pair atomic : Bool) (initialStatus : PhysMemRetStatus) (value : BitVec (n * 8)) :
    SailM (BitVec (n * 8)) :=
  if atomic then physicalReadWord ad n acc
  else if aligned && pair then do
    ArmFull.assert (n == 8 || n == 16) "sail-inputs/03-v8_base.sail:28041.37-28041.38"
    let half := n / 2
    let _ ← (do let label ← occLabel 1634; Sail.BitVec.castWidth (m := half * 8) <$>
                  undefined_bitvector_at label (half * 8))
    let _ ← (do let label ← occLabel 1635; Sail.BitVec.castWidth (m := half * 8) <$>
                  undefined_bitvector_at label (half * 8))
    let both ← physicalReadHalves ad half acc
    pure (Sail.BitVec.castWidth both)
  else do
    let r ← forIn (m := SailM) (RangeFold.bounds n) (ad, initialStatus, value) (physicalReadByte
        acc)
    pure r.2.2

/-- The normal-WB case is atomic. Otherwise an ordered access requires alignment,
and the model's plain unaligned case uses its fixed LSE2 choice. -/
def transferAtomic (address : BitVec 64) (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair initial : Bool) : SailM Bool :=
  if ((ad.memattrs.memtype == .MemType_Normal) && (ad.memattrs.inner.attrs == MemAttr_WB)) &&
      (ad.memattrs.outer.attrs == MemAttr_WB) then pure true
  else if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc) then do
    let reject ← (if !aligned then do
        let permit ← ConstrainUnpredictableBool .Unpredictable_MISALIGNEDATOMIC
        pure (!permit)
      else pure false : SailM Bool)
    if reject then do
      let fault ← AlignmentFault acc
      AArch64_Abort address fault
      pure initial
    else pure true
  else if aligned then pure (!pair)
  else __IMPDEF_boolean "FEAT_LSE2: access is atomic"

end IsaWitness.Std.Mem.Store
