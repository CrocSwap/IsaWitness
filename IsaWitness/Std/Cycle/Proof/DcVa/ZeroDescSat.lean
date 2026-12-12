/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcMappedAddr
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-! # D378/A26 ZeroDescSat: the DC ZVA descriptor and scope at an actual mapped zero

At a strong call state `s` (`ExecInvW W sX s` under `GapCtx W sX`), for a VA whose configuration maps it to a
normal readable and writable leaf at `pa` for the DC ZVA access (`DcMapped`), the model's constructor
`CreateAccDescDCZero false true` gives a descriptor `acc` with `DcZeroDesc s.regs acc` and `DcScope s va acc c`. With
that descriptor the translation succeeds without fault at `pa`, so the zero has a nonempty translated write
(`zeroDesc_mapped`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

/-- **ZeroDescSat.** -/
theorem zeroDesc_mapped {W : Footprint} {sX s : State} {c : Translate.Cfg} {va : BitVec 64} {pa : Nat}
    (hC : GapCtx W sX) (hs : ExecInvW W sX s) (hc : cfgAt s va = some c)
    (mapped : DcMapped c (memOf s) ⟨false, false, true, true⟩ va pa) (size : Int) :
    ∃ acc : AccessDescriptor, DcZeroDesc s.regs acc ∧ DcScope s va acc c ∧
      acc.acctype = .AccessType_DCZero ∧ accessOf acc true = ⟨false, false, true, true⟩ ∧
      ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
        IsFault ad = false ∧ ad.paddress.address.toNat = pa := by
  have uc := SysOpsW.userCtx_of_strong hs.1.1
  obtain ⟨acc, t, h, -, -, -⟩ := Mem.createAccDescDCZero_same false true s uc.el0 uc.noAArch32Above uc.aa64el0
    uc.securityEncoding uc.aarch64 hs.1.1.2.1.1.2.1
  have hd : DcZeroDesc s.regs acc := ⟨s, t, rfl, h⟩
  obtain ⟨c', I, hk⟩ := dcZero_scope hC hs va acc hd
  have ec : c' = c := Option.some.inj (I.cfg.symm.trans hc)
  subst c'
  have hw : acc.write = true := by
    rcases I.kind.2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [hk] at h1; cases h1
    · rw [hk] at h1; cases h1
    · exact h2
  have ae : accessOf acc true = ⟨false, false, true, true⟩ := by
    unfold accessOf
    rw [I.kind.1, hw, hk]
    rfl
  obtain ⟨ad, u, hrun, hf, hpa⟩ := dcMapped_run I (by rw [ae]; exact mapped) size
  exact ⟨acc, hd, I, hk, ae, ad, u, hrun, hf, hpa⟩

/-- Non-vacuity of the DC ZVA descriptor and scope antecedents at the same strong state. -/
theorem zeroDesc_scope_of_strong {W : Footprint} {sX s : State} (hC : GapCtx W sX) (hs : ExecInvW W sX s)
    (va : BitVec 64) :
    ∃ (acc : AccessDescriptor) (c : Translate.Cfg), DcZeroDesc s.regs acc ∧ DcScope s va acc c ∧
      acc.acctype = .AccessType_DCZero := by
  have uc := SysOpsW.userCtx_of_strong hs.1.1
  obtain ⟨acc, t, h, -, -, -⟩ := Mem.createAccDescDCZero_same false true s uc.el0 uc.noAArch32Above uc.aa64el0
    uc.securityEncoding uc.aarch64 hs.1.1.2.1.1.2.1
  have hd : DcZeroDesc s.regs acc := ⟨s, t, rfl, h⟩
  obtain ⟨c, I, hk⟩ := dcZero_scope hC hs va acc hd
  exact ⟨acc, c, hd, I, hk⟩

end
end IsaWitness.Std.Cycle.Proof.DcVa
