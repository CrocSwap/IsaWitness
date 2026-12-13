/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.S1

@[expose] public section

/-!
# IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
[F], D875: OPEN facts of `Arch.Translate.Internal.IgpCongr`. Each field says one model function
commutes with every write to `InGuardedPage` (`WKeep`). The closure tactic does not prove these
long functions within the C4 budget; the IgpCongr chain takes this class as an instance argument.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.WKeep

class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts : Prop where
  translationRegime : ∀ (el : BitVec 2), WKeep Register.InGuardedPage (TranslationRegime el)
  s1ttwParamsEL10 : ∀ (varange : VARange),
      WKeep Register.InGuardedPage (AArch64_S1TTWParamsEL10 varange)
  s1ttwParamsEL20 : ∀ (ss : SecurityState) (varange : VARange),
      WKeep Register.InGuardedPage (AArch64_S1TTWParamsEL20 ss varange)
  s1ttwParamsEL2 : ∀ (ss : SecurityState),
      WKeep Register.InGuardedPage (AArch64_S1TTWParamsEL2 ss)

end
