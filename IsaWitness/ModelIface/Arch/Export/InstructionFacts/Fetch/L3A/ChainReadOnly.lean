/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.ModelIface.Arch.Fetch.L3A.ChainWalkDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainReadOnly

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
set_option autoImplicit false

theorem halves :
    ∀ [IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State)
      (va : BitVec (64 : Nat)),
      Or
        (Eq.{1} (IsaWitness.Std.Translate.cfgAt s va)
          (IsaWitness.Std.Translate.cfgAt s (BitVec.ofNat (64 : Nat) (0 : Nat))))
        (Eq.{1} (IsaWitness.Std.Translate.cfgAt s va)
          (IsaWitness.Std.Translate.cfgAt s
            (BitVec.ofNat (64 : Nat) (18446462598732840960 : Nat)))) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.halves

theorem readOnly :
    ∀ [IsaWitness.ModelIface.ModelFacts.ForArch] {s : IsaWitness.Std.State} {tb ent : Nat → Nat}
      {page : Nat},
      (∀ (va : BitVec (64 : Nat)) (c : IsaWitness.Std.Translate.Cfg),
          Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
            IsaWitness.ModelIface.Arch.L3A.Chain.ChainLayout c (IsaWitness.Std.Translate.memOf s)
              tb ent page) →
        (∀ (va : BitVec (64 : Nat)) (c : IsaWitness.Std.Translate.Cfg),
            Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
              Eq.{1}
                (c.el0Perms { }
                    (IsaWitness.Std.Translate.readDesc (IsaWitness.Std.Translate.memOf s) c.ee
                        (ent (3 : Nat))).toNat).w
                Bool.false) →
          ∀ (va : BitVec (64 : Nat)), Eq.{1} (IsaWitness.Std.Leak.el0WritePA? s va) Option.none.{0} :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.Chain.readOnly

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
