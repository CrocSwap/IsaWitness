/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate
set_option autoImplicit false

theorem TranslateKind.ofV1 {t : AccessType}
    (h : t = AccessType.AccessType_GPR ∨ t = AccessType.AccessType_IFETCH ∨ t =
        AccessType.AccessType_ASIMD) :
    TranslateKind t := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem DataKind.ofV1 {t : AccessType} (h : t = AccessType.AccessType_GPR ∨ t =
    AccessType.AccessType_ASIMD) :
    DataKind t := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem DataKind.translateKind {t : AccessType} (h : DataKind t) : TranslateKind t := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Every V1 scope is a V2 scope. -/
theorem InScope.toV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (I : InScope s
    va acc c) :
    InScopeV2 s va acc c :=
  ⟨I.cfg, I.el0, I.nonsecure, TranslateKind.ofV1 I.kind, I.plain, I.s1on, I.execEL0, I.aarch64,
      I.aa64el0, I.noA32, I.curSS, I.noSPE, I.debugQuiet, I.descMem⟩

end IsaWitness.Std.Translate
end
