/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.ArchFacts

/-!
# The named model assumption follows from an in-scope configuration

`cfgAt` requires the model's TLB switch to be off, so `cfgAt s va = some c` gives `__tlb_enabled =
false`, the
unfolded `Cycle.ModelTlbDisabled s` (stated unfolded so the arch lane does not import the
cycle-statement lane).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

theorem modelTlbDisabled_of_cfgAt {s : State} {va : BitVec 64} {c : Cfg} (h : cfgAt s va = some c) :
    Register.__tlb_enabled.get s.regs = false := by
  cases ht : Register.__tlb_enabled.get s.regs
  · rfl
  · have ht' : s.regs.bank_Bool Bank_Bool.__tlb_enabled = true := ht
    unfold cfgAt at h
    simp [need, ht'] at h

end IsaWitness.Std.ArchFacts

end
