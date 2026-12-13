module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- `AArch64_GetS1TTWParams` (EL1&0, upper VA half) computes the same walk parameters (`wpProj`) in
any two runs from
the same registers, when the selected granule field is a valid encoding of a granule the model
implements: its oracle
draws are dead. -/
theorem WpEL10Hi_det (va : BitVec 64) (s0 : State) (tg : TGx)
    (hva : (AArch64_GetVARange va == VARange.VARange_LOWER) = false)
    (hdec : decodeTG1 (_get_TCR_EL1_Type_TG1 (Register.TCR_EL1.get s0.regs)) = some tg)
    (hEL2 : EvalTo (EL2Enabled ()) s0 false)
    (hHas : EvalTo (AArch64_HaveS1TG tg) s0 true) :
    DetH (AArch64_GetS1TTWParams .Regime_EL10 .SS_NonSecure va)
      (AArch64_GetS1TTWParams .Regime_EL10 .SS_NonSecure va) s0 (fun a b => wpProj a = wpProj b) :=
          by
  unfold decodeTG1 at hdec
  split at hdec <;> (try simp only [Option.some.injEq, reduceCtorEq] at hdec) <;> subst hdec <;>
    (unfold AArch64_GetS1TTWParams; det_tac)

end IsaWitness.Std.Translate.Proof
