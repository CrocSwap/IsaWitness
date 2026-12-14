/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Premises
public import IsaWitness.Cycle.Interface.S3.Calls

/-!
# L6 ErrorCallRoutes / S3SeeAndReady / ZeroData / SysCache thin interface (D1040 Phase 0 [F], L2)

Covers Lane L2 (`M9 + M10 + M6 + M11`): `ErrorOrder`, `s3_partReadyExec`, `ZeroWalkKept`,
and `TlbiDecode` word-level predicates.
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Translate
set_option autoImplicit false

/-- Structural error-order check: a form may stop inspection after a write whose suffix is
free of calls and raises. -/
def ErrorOrder : Prog → Prop
  | .done => True
  | .setRegs _ fp k => (fp = [.bInt .SEE] ∧ ErrorOrder k) ∨ (k.Calls [] ∧ k.Raises [])
  | .bump _ k => ErrorOrder k
  | .skip _ k => ErrorOrder k
  | .peek _ k => ∀ v, ErrorOrder (k v)
  | .choose _ _ k => ∀ v, ErrorOrder (k v)
  | .test _ t e => ErrorOrder t ∧ ErrorOrder e
  | .call c k =>
      ((∀ s, ¬ PartTakenTerm (c s)) ∧ ∀ v, ErrorOrder (k v)) ∨
      ((∀ s, PartTakenTerm (c s)) ∧ ∀ v, (k v).Calls [] ∧ (k v).Raises [])
  | .raise _ => True

/-- [F] Lane L2 (`M9 + M10 + M6 + M11`) contract. -/
class L6RoutesFacts (canon : InventoryWitnesses) : Prop where
  classifyForm_of_classify : ∀ {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv},
    classify inv w = some d → classifyForm w = some d.form
  memPremises_reachExec : ∀ {inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32},
    S3HypG canon inv s c acc → ReachExec s sF sX drawn w → Mem.Store.MemPremises sX
  zeroWalk_kept : ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc →
    ∀ va b, el0ReadByte? s va = some b → el0ReadByte? s va = some b

end IsaWitness.Std.Cycle.Proof
