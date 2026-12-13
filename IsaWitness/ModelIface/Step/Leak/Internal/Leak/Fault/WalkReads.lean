/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkTranslate
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem reads_aligned (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (al : Bool) :
    (translate c m (accessOf acc al) va).reads = (translate c m (accessOf acc true) va).reads := by
  by_cases h : (c.epd || c.vaOutOfRange (accessOf acc al) va || c.e0pd) = true
  · have h' : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true := h
    unfold translate
    rw [ite_eq_left h, ite_eq_left h']
  · rw [translate_reads _ _ _ _ h, translate_reads _ _ _ _ (show ¬ (c.epd ||
      c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true from h)]

/-- The actual walk's reads, including a leaf reread for a faulting update, are backed
by the descriptor bytes in scope. No quantification over unrelated registers. -/
public theorem walk_no_gic {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (al : Bool) {alt : Alt} {es : List Event}
    (hmem : alt ∈ (translate c (memOf s) (accessOf acc al) va).alts)
    (accesses : memAccesses es = accessesOf (translate c (memOf s) (accessOf acc al) va) alt.update)
        :
    ∀ e ∈ es, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat := by
  rintro _ hm pa n v k tag rfl
  have read : (false, pa, n) ∈ memAccesses es :=
    List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  rw [accesses] at read
  unfold accessesOf at read
  rw [List.mem_append] at read
  have addr : pa ∈ (translate c (memOf s) (accessOf acc al) va).reads := by
    rcases read with h | h
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
      cases eq
      exact ha
    · cases hu : alt.update with
      | none => rw [hu] at h; cases h
      | some u =>
        have hit := (updateIsFlags _ _ _ _ _ _ hmem hu).2.1
        simp only [hu, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, Bool.false_eq_true,
          false_and, or_false, true_and] at h
        exact h.1.symm ▸ hit
  rw [reads_aligned] at addr
  exact (scope.descMem pa addr 0 (by decide)).2.1
end IsaWitness.Std.Leak
