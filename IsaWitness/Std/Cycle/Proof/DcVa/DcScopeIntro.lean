/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import all IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Std.Kit.Translate.Internal.Equiv

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

/-- A GPR descriptor with identical direction has the same abstract walk. Transfer
only the backing and environment, checking the regime query for each cache kind. -/
public theorem dcScope_of_fields {W : Footprint} {sX u : State}
    (hC : GapCtx W sX) (hu : ExecInvW W sX u) (va : BitVec 64) (a : AccessDescriptor)
    (hel : a.el = EL0) (hns : a.ss = SecurityState.SS_NonSecure) (hk : DcKind a)
    (hp : a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
      a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false) :
    ∃ c, DcScope u va a c := by
  let g := { a with acctype := AccessType.AccessType_GPR }
  obtain ⟨c, I⟩ := inScope_of_execInvW (dataMemoryBacked_of_gapCtx hC) hu va g hel hns (.inl rfl) hp
  have same : Translate.accessOf a true = Translate.accessOf g true := by
    unfold Translate.accessOf
    rcases hk.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
  refine ⟨c, I.cfg, hel, hns, hk, hp, ?_, I.execEL0, I.aarch64, I.aa64el0, I.noA32,
    I.curSS, I.noSPE, I.debugQuiet, ?_⟩
  · obtain ⟨_, hf⟩ := cfgAt_facts I.cfg
    have eq : ∀ r, Translate.isV1Regime r = true →
        Translate.runVal (AArch64_S1Enabled r a.acctype) u =
        Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
      intro r hv
      cases r <;> simp only [Translate.isV1Regime] at hv
      all_goals try cases hv
      all_goals rcases hk.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
    exact (eq _ hf.v1).trans I.s1on
  · rw [same]
    exact I.descMem

end IsaWitness.Std.Cycle.Proof.DcVa
