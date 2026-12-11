/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv

/-!
# S3 write side: a successful store keeps the execution invariant

The normal-result half of a store call's `hCall` obligation in `prog_runOK_execInv`: a store described by the S1
`StorePost` from a state satisfying `ExecInv sX` (registers unchanged, the leaf update then the bytes inside one page)
ends in a state satisfying `ExecInv sX`. Tags are a premise (`StorePost` does not state them; pending the S1
amendment).
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **A successful store keeps `ExecInv`.** -/
theorem execInv_storePost {sX s s' : State} (hB : DataMemoryBacked sX) (hI : ExecInv sX s)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true) {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.StorePost s (Translate.translate c (Translate.memOf s) acc va) c.ee n v s')
    (htags : s'.tags = s.tags) :
    ExecInv sX s' := by
  have hr : s'.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
  obtain ⟨hW, hA⟩ := execInv_iff.1 hI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hW
  have hcfgX : Translate.cfgAt sX va = some c := (h5 va).symm.trans hcfg
  refine execInv_iff.2 ⟨execW_iff.2 ⟨UserView.Decode.cycleExecReady_sameRegs hr h1, hr ▸ h2, hr ▸ h3, hr ▸ h4,
    fun va' => (Translate.Proof.cfgAt_regs_only s s' va' hr).trans (h5 va'), ?_⟩, hr ▸ hA⟩
  exact takenInv_storePost hB h6 hcfgX hf hw hpage hpost htags

/-- **A successful store keeps `ExecInvW`** (registers unchanged, so the footprint conjunct carries over). -/
theorem execInvW_storePost {W : Footprint} {sX s s' : State} (hB : DataMemoryBacked sX) (hI : ExecInvW W sX s)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt s va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true) {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.StorePost s (Translate.translate c (Translate.memOf s) acc va) c.ee n v s')
    (htags : s'.tags = s.tags) :
    ExecInvW W sX s' := by
  have hr : s'.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
  obtain ⟨hE, hW⟩ := execInvW_iff.1 hI
  exact execInvW_iff.2 ⟨execInv_storePost hB hE hcfg hf hw hpage hpost htags, hr ▸ hW⟩

end

end IsaWitness.Std.Cycle.Proof
