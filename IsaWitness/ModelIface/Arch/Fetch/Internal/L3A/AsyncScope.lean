/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts
import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.ModelIface.Arch.L3A
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

private theorem s1en_det (r : Regime) (hr : isV1Regime r = true) (a : AccessType) (s0 : State) :
    DetH (AArch64_S1Enabled r a) (AArch64_S1Enabled r a) s0 (fun x y => x = y) := by
  cases r <;> simp [isV1Regime] at hr <;> (unfold AArch64_S1Enabled; det_tac)

theorem scope_of_walk {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = s.regs)
    (walk : translate c (memOf t) (accessOf acc true) va =
      translate c (memOf s) (accessOf acc true) va)
    (kept : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i)) : InScope t va acc c
        := by
  have v1 := (cfgAt_facts scope.cfg).choose_spec.v1
  refine {
    cfg := cfgAt_some_of_regs scope.cfg regs
    el0 := scope.el0
    nonsecure := scope.nonsecure
    kind := scope.kind
    plain := scope.plain
    s1on := (runVal_same_regs (s1en_det c.regime v1 acc.acctype s) regs).trans scope.s1on
    execEL0 := by simpa only [regs] using scope.execEL0
    aarch64 := by simpa only [regs] using scope.aarch64
    aa64el0 := by simpa only [regs] using scope.aa64el0
    noA32 := by simpa only [regs] using scope.noA32
    curSS := (runVal_same_regs (css_det s) regs).trans scope.curSS
    noSPE := by simpa only [regs] using scope.noSPE
    debugQuiet := by simpa only [regs, runVal_same_regs (gde_det s) regs,
      runVal_same_regs (halt_det s) regs] using scope.debugQuiet
    descMem := ?_ }
  rw [walk]
  intro a ha i hi
  rw [kept a ha i hi]
  exact scope.descMem a ha i hi
theorem memPremises_of_regs
    [h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    {s t : State} (m : Store.MemPremises s) (hel : s.regs.PSTATE.EL = 0#2)
    (regs : t.regs = s.regs) : Store.MemPremises t :=
  ⟨by rw [regs]; exact m.lse2, by rw [regs]; exact m.noMTE2,
    (runVal_same_regs (h.alignmentEnforced_det s hel) regs).trans m.noAlignCheck⟩

end IsaWitness.ModelIface.Arch.L3A
