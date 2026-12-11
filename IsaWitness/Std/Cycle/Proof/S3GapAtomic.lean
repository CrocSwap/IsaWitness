module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3AtomicCall

/-! # Gap 6 (`memAtomicArgs`) at `PartTakenQ`: building blocks

`atomicChunks_of_execInvW`: the per-alternative data-chunk obligation of `MemAtomicPremise`, from
`DataMemoryBacked sX` and `ExecInvW`: an access inside one 16-byte quantity stays in its 4 KiB page
(`page_of_quantity`), so `takenInv_pageBacked` gives non-MMIO, present bytes. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem atomicChunks_of_execInvW {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {va : BitVec 64} {c : Translate.Cfg}
    (hcfg : Translate.cfgAt u va = some c) {a : Translate.Access} (hf : a.fetch = false) {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) a va).alts,
      ∀ pa at' g p, alt.outcome = .ok pa at' g p →
        DataChunk (Translate.applyUpdate c.ee u.mem alt.update) pa n := by
  intro hQ alt halt pa at' g p hok
  have hpage := page_of_quantity width hQ halt hok
  have hpos : 0 < n := by omega
  have hoff : pa % 4096 + n ≤ 4096 := by
    have h := hpage (n - 1) (by omega)
    omega
  have hcfgEq : Translate.cfgAt u va = Translate.cfgAt sX va := hI.1.1.2.2.2.2.1 va
  obtain ⟨hmm, _, hsome⟩ :=
    takenInv_pageBacked hB (takenInv_of_execInvW hI) hcfg hcfgEq hf halt hok hoff
  exact ⟨hmm, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

end

end IsaWitness.Std.Cycle.Proof
