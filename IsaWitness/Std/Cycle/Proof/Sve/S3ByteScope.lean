/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQ
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
public import IsaWitness.Std.Kit.Translate.Internal.SveScopeLift
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Arch.Translate.Internal.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section
/-- Derive `Translate.InScopeV2 u va acc c` directly from `DataMemoryBacked sX`, `ExecInvW W sX u`,
and the pure Q-side access descriptor shape. -/
theorem inScope_of_execInvWV2 {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (va : BitVec 64) (acc : AccessDescriptor)
    (hEl0 : acc.el = EL0) (hNs : acc.ss = SecurityState.SS_NonSecure)
    (hKind : DataKind acc.acctype)
    (hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) :
    ∃ c : Translate.Cfg, Translate.InScopeV2 u va acc c := by
  let g := { acc with acctype := AccessType.AccessType_GPR }
  obtain ⟨c, I⟩ := inScope_of_execInvW hB hI va g hEl0 hNs (.inl rfl) hPlain
  have same : Translate.accessOf acc true = Translate.accessOf g true := by
    unfold Translate.accessOf
    rcases hKind with e | e | e <;> rw [e] <;> rfl
  refine ⟨c, I.cfg, hEl0, hNs, hKind.translateKind, hPlain, ?_, I.execEL0, I.aarch64, I.aa64el0, I.noA32,
    I.curSS, I.noSPE, I.debugQuiet, ?_⟩
  · obtain ⟨_, hf⟩ := Translate.Proof.cfgAt_facts I.cfg
    have eq : ∀ r, Translate.isV1Regime r = true →
        Translate.runVal (AArch64_S1Enabled r acc.acctype) u =
        Translate.runVal (AArch64_S1Enabled r .AccessType_GPR) u := by
      intro r hv
      cases r <;> simp only [Translate.isV1Regime] at hv
      all_goals try cases hv
      all_goals rcases hKind with e | e | e <;> rw [e] <;> rfl
    exact (eq _ hf.v1).trans I.s1on
  · rw [same]
    exact I.descMem

/-- The SVE byte read clause's scope under the invariant (`readQ_scope` for `SveByteReadQ`). -/
theorem sveByteReadQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : SveByteReadQ u n acc)
    (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScopeV2 u va acc c := by
  obtain ⟨_, hTy, _, _, _, _, _, _, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  exact inScope_of_execInvWV2 hB hI va acc hEl0 hNs (Or.inr (Or.inr hTy)) ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩

/-- The SVE byte write clause's scope under the invariant (`writeQ_scope` for `SveByteWriteQ`). -/
theorem sveByteWriteQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : SveByteWriteQ u n acc)
    (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScopeV2 u va acc c := by
  obtain ⟨_, hTy, _, _, _, _, _, _, _, _, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩ := hQ
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW hI hEl hSs hTx
  exact inScope_of_execInvWV2 hB hI va acc hEl0 hNs (Or.inr (Or.inr hTy)) ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩

end
end IsaWitness.Std.Cycle.Proof
