module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Assemble
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsUpd

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.AFDB` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.AFDB`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate



omit hMF in
/-- The two guards in the v1 permission/update path of the frozen loop. -/
def descriptorFlags (w : S1TTWParams) (acc : AccessDescriptor) (f : FaultRecord)
    (descriptor : BitVec 128) : SailM (Bool × Bool) := do
  let af ← if w.ha == 1#1 then AArch64_SettingAccessFlagPermitted f else pure false
  let allowed ← AArch64_SettingDirtyStatePermitted f
  let db := allowed && (w.ha == 1#1) && (w.hd == 1#1) &&
    ((w.pie == 1#1) || ((BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access descriptor 51]))
        == 1#1)) &&
    acc.write && !(acc.acctype == AccessType.AccessType_AT ||
      (acc.acctype == AccessType.AccessType_IC || acc.acctype == AccessType.AccessType_DC))
  pure (af, db)

omit hMF in
/-- The model's two guards use the same HA, HD, DBM and store bits as the spec.
The producing choices are retained at permission or alignment faults. -/
def descriptorFlagsRel (c : Cfg) (acc : AccessDescriptor) (f : FaultRecord) (d : BitVec 64)
    (flags : Bool × Bool) : Prop :=
  ∃ af db, afAllowed f af ∧ dbAllowed f db ∧
    flags.1 = (c.ha && af) ∧ flags.2 = (c.dbmWritable d.toNat && acc.write && db)

omit hMF in
/-- The descriptor update used by the 64-bit walker, embedded in the common 128-bit slot. -/
def applyDescriptorFlags (descriptor : BitVec 128) (af db : Bool) : BitVec 128 :=
  let withAF := if af then Sail.BitVec.update descriptor 10 (Bit 1#1) else descriptor
  if db then Sail.BitVec.update withAF 7 (Bit 0#1) else withAF

-- CORE: truncation commutes with the two in-width flag updates.
end IsaWitness.Std.Translate.Proof
