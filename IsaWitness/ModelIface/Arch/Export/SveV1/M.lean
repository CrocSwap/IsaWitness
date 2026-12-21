/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.KitTranslate.SveScopeDefs
import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope
public import IsaWitness.ModelIface.Arch.Memory.Defs.DataLoadAccV2
public import IsaWitness.ModelIface.Arch.Memory.Defs.DataStoreAccV2

@[expose] public noncomputable section
open ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open Translate Mem.Store
set_option autoImplicit false

variable {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_SVE)
include kind

/-- Only the proof of scope uses the GPR projection. The logged request keeps the
actual SVE descriptor, including the streaming bit and MPAM label. -/
theorem byteScope {s : State} {va : BitVec 64} {c : Cfg} :
    InScopeV2 s va acc c ↔ InScope s va { acc with acctype := .AccessType_GPR } c := by
  have eq : accessOf acc true = accessOf { acc with acctype := .AccessType_GPR } true := by
    unfold accessOf
    rw [kind]
    rfl
  constructor
  · intro h
    refine ⟨h.cfg, h.el0, h.nonsecure, .inl rfl, h.plain, h.s1on, h.execEL0, h.aarch64,
      h.aa64el0, h.noA32, h.curSS, h.noSPE, h.debugQuiet, ?_⟩
    rw [← eq]
    exact h.descMem
  · intro h
    refine ⟨h.cfg, h.el0, h.nonsecure, .inr (.inr (.inr kind)), h.plain, h.s1on,
      h.execEL0, h.aarch64, h.aa64el0, h.noA32, h.curSS, h.noSPE, h.debugQuiet, ?_⟩
    rw [eq]
    exact h.descMem

theorem byteAccessKind (store : Bool) (w : acc.write = store) (r : acc.read = !store)
    (plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false) :
    if store then DataStoreAccV2 acc else DataLoadAccV2 acc := by
  have data : DataKind acc.acctype := .inr (.inr kind)
  cases store
  · exact ⟨data, w, r, plain⟩
  · exact ⟨data, w, r, plain⟩

end IsaWitness.Std.SveV1
