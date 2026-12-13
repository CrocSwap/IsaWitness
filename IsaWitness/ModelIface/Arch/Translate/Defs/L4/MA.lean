module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L4.MA` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L4.MA`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
protected def ldfAttrs (n : BitVec 4) : BitVec 2 :=
  if n == 4#4 then MemAttr_NC else if n.getLsbD 2 then MemAttr_WB else MemAttr_WT

omit hMF in
protected def ldfHints (n : BitVec 4) : BitVec 2 := n.extractLsb' 0 2

open IsaWitness.Std.Translate.Proof (ldfAttrs ldfHints)

omit hMF in
/-- The long-descriptor nibble fixes cacheability and, when assigned, hints and transience. -/
def LdfRel (n : BitVec 4) (m : MemAttrHints) : Prop :=
  m.attrs = ldfAttrs n ∧
  (ldfAttrs n ≠ MemAttr_NC → m.hints = ldfHints n) ∧
  (ldfAttrs n ≠ MemAttr_NC → ldfHints n ≠ MemHint_No → m.transient = !n.getLsbD 3)

omit hMF in
protected def shareRel (sh : BitVec 2) (m : Shareability) : Prop :=
  (sh = 0#2 → m = .Shareability_NSH) ∧
  (sh = 2#2 → m = .Shareability_OSH) ∧
  (sh = 3#2 → m = .Shareability_ISH)

omit hMF in
protected def deviceAt (b : BitVec 2) : DeviceType :=
  if b == 0#2 then .DeviceType_nGnRnE
  else if b == 1#2 then .DeviceType_nGnRE
  else if b == 2#2 then .DeviceType_nGRE
  else .DeviceType_GRE

open IsaWitness.Std.Translate.Proof (shareRel deviceAt)

omit hMF in
protected def normalRel (a : BitVec 8) (m : MemoryAttributes) : Prop :=
  m.memtype = .MemType_Normal ∧
  if a = 0x40#8 then m.outer.attrs = MemAttr_NC ∧ m.inner.attrs = MemAttr_NC ∧ m.xs = 0#1
  else if a = 0xa0#8 then
    m.outer.attrs = MemAttr_WT ∧ m.inner.attrs = MemAttr_WT ∧
    m.outer.hints = MemHint_RA ∧ m.inner.hints = MemHint_RA ∧
    m.outer.transient = false ∧ m.inner.transient = false ∧ m.xs = 0#1
  else if a = 0xf0#8 then
    m.outer.attrs = MemAttr_WB ∧ m.inner.attrs = MemAttr_WB ∧
    m.outer.hints = MemHint_RWA ∧ m.inner.hints = MemHint_RWA ∧
    m.outer.transient = false ∧ m.inner.transient = false ∧ m.xs = 0#1
  else
    LdfRel (a.extractLsb' 4 4) m.outer ∧ LdfRel (a.extractLsb' 0 4) m.inner ∧
    m.xs = (if ldfAttrs (a.extractLsb' 4 4) == MemAttr_WB &&
        ldfAttrs (a.extractLsb' 0 4) == MemAttr_WB then 0#1 else 1#1)

open IsaWitness.Std.Translate.Proof (normalRel)

omit hMF in
protected def classRel (a : BitVec 8) (m : MemoryAttributes) : Prop :=
  if a.extractLsb' 4 4 = 0#4 then
    m.memtype = .MemType_Device ∧ m.device = deviceAt (a.extractLsb' 2 2) ∧
    m.xs = BitVec.ofBool (!a.getLsbD 0)
  else normalRel a m

open IsaWitness.Std.Translate.Proof (classRel)

omit hMF in
/-- Fields assigned by the admitted 64-bit AArch64 MAIR decode. For reserved SH=01,
the model selects the shareability. The Device field is assigned only for Device
memory, and unassigned Normal hints remain oracle values. -/
def maRel (a : BitVec 8) (sh : BitVec 2) (m : MemoryAttributes) : Prop :=
  shareRel sh m.shareability ∧ m.notagaccess = false ∧
  m.tags = (if a = 0xf0#8 then .MemTag_AllocationTagged else .MemTag_Untagged) ∧ classRel a m

end IsaWitness.Std.Translate.Proof
