/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.AsyncDesc

@[expose] public noncomputable section

/-! # User Lane L3A (M8): `AsyncDescWrites` — fold-write transport of translation and injectivity -/

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem async_walk_outside {s t : State} {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads, ∀ i < 8, w.1 ≠ a + i)
    (va : BitVec 64) (c : Cfg) (cfg : cfgAt s va = some c)
    (a : Nat) (ha : a ∈ (translate c (memOf s) readAccess va).reads)
    (i : Nat) (hi : i < 8) : t.mem.get? (a + i) = s.mem.get? (a + i) := by
  rw [mem]
  exact fold_bytes_outside ws s.mem (fun w hw => away w hw va c cfg a ha i hi)

theorem async_translate_writes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads, ∀ i < 8, w.1 ≠ a + i)
    {va : BitVec 64} {c : Cfg} (cfg : cfgAt s va = some c) (acc : Access) :
    translate c (memOf t) acc va = translate c (memOf s) acc va :=
  async_translate (async_walk_outside mem away) cfg acc

theorem async_inj_writes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {ws : List (Nat × BitVec 8)} {P : BitVec 64 → Prop}
    (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads, ∀ i < 8, w.1 ≠ a + i)
    (inj : El0PAInjOn s P) : El0PAInjOn t P :=
  async_inj regs (async_walk_outside mem away) inj

end IsaWitness.Cycle.Proof.User.Translation
