module
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.TakenMemStepsDefs
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
public import IsaWitness.Std.Arch.Exception.Defs.AbortSyndromeRuns

/-! # The DC / IC translation contract (decisions 170, 194)

The 14 EL0 by-VA cache-maintenance leaves (`DcVa.dcByVa_sysLeafOK`) translate a user VA with access type DC or IC.
`Translate.InScope.kind` covers only the GPR / ASIMD access types, so the translation step for these access types
is a named premise. Its form is outcome-universal (decision 194): every outcome of building the descriptor and
translating is constrained, and nothing is asserted to exist. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

/-- Outcome clause for a run `r` of `CreateAccDesc{DC,IC} cr >>= TranslateAddress va _ true size` from a strong call
state `u`. A normal outcome with a non-faulting descriptor keeps `ExecInvW W sX`. A faulting one has the
translation-fault shape, is not an instruction fetch, and keeps the registers, the tags and the taken-memory
invariant. Every throw is an allowed `RunOK2` exception outcome. -/
@[expose] def DcTranslateOutcome (W : Footprint) (sX u : State)
    (r : EStateM.Result (Sail.Error exception) State AddressDescriptor) : Prop :=
  (∀ ad u', r = .ok ad u' →
    (IsFault ad = false → ExecInvW W sX u') ∧
    (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧
      (ad.fault.access.acctype == .AccessType_IFETCH) = false ∧
      u'.regs = u.regs ∧ u'.tags = u.tags ∧ TakenInv sX u')) ∧
  (∀ e u', r = .error e u' →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (.error e u' : EStateM.Result (Sail.Error exception) State Unit))

/-- **The DC / IC translation contract** (decisions 170, 194): from every strong call state, every outcome of building
the data-cache (DC by VA) or instruction-cache (IC IVAU) access descriptor and translating its VA satisfies
`DcTranslateOutcome`. Named premise until plan item 2.6a extends `Translate.InScope.kind` to these access types. -/
@[expose] def DcTranslateContract (W : Footprint) (sX : State) : Prop :=
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTranslateOutcome W sX u ((CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u)) ∧
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTranslateOutcome W sX u ((CreateAccDescIC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u))

end

end IsaWitness.Std.Cycle.Proof.DcVa
