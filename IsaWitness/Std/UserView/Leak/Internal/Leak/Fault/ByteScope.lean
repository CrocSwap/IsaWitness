/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.CallBacking
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import IsaWitness.Std.Arch.Fetch.FetchTransport
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem at_byte {s u sX : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX u) (regs : u.regs = s.regs)
    (memory : MemPremises s) (x : BitVec 64) :
    ∃ d, InScope u x acc d ∧ d.regime = .Regime_EL20 ∧ cfgAt s x = some d ∧ MemPremises u := by
  obtain ⟨d, here⟩ := inScope_of_execInvW back inv x acc scope.el0 scope.nonsecure kind scope.plain
  have cfg := (cfgAt_regs_only s u x regs).symm.trans here.cfg
  obtain ⟨_, orig⟩ := cfgAt_facts scope.cfg
  obtain ⟨_, later⟩ := cfgAt_facts cfg
  refine ⟨d, here, (Option.some.inj (later.regime.symm.trans orig.regime)).trans host, cfg,
    regs ▸ memory.lse2, regs ▸ memory.noMTE2, ?_⟩
  exact (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck

private theorem ram_byte {s : State} (back : DataMemoryBacked s) {x : BitVec 64} {d : Cfg}
    (cfg : cfgAt s x = some d) {a : Access} (nf : a.fetch = false)
    (alt : Alt) (ha : alt ∈ (translate d (memOf s) a x).alts)
    (pa : Nat) (attrs : Attrs) (ng gp : Bool) (ok : alt.outcome = .ok pa attrs ng gp) :
    (∀ i < 1, isMMIO (pa + i) = false) ∧ pa + 1 ≤ 2^56 ∧
      ∀ i < 1, ((applyUpdate d.ee s.mem alt.update).get? (pa + i)).isSome :=
  takenInv_pageBacked back (takenInv_refl s) cfg rfl nf ha ok (by omega)
end IsaWitness.Std.Leak
