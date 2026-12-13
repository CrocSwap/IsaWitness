/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.S1Top

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.TopFull` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.TopFull`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate


omit hMF in
/-- What `AArch64_FullTranslate` returns, against a spec outcome (`Agrees` without the virtual
address, which
`AArch64_TranslateAddress` sets afterwards). -/
def FullOut (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (o : Outcome) (ad :
    AddressDescriptor) :
    Prop :=
  match o with
  | .ok pa a _ _ => ad.fault.statuscode = Fault.Fault_None ∧ ad.paddress.address.toNat = pa ∧
    ad.paddress.paspace = PASpace.PAS_NonSecure ∧ AttrsAgree s va c a ad.memattrs
  | .fault k l => ad.fault.statuscode = k.code ∧ ad.fault.level = l ∧ ad.fault.access = acc ∧
    ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf = .GPCF_None

end IsaWitness.Std.Translate.Proof
