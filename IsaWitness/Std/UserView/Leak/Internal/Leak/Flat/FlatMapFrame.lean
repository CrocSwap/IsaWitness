/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Arch.Fetch.FetchTransport

/-! # A48: the flat mapping premises survive configuration-preserving steps

`DescDisjoint` and `El0PAInjOn` read the state only through `cfgAt`, `memOf` and `el0ReadPA?`. A step that keeps
`cfgAt` at every address and the memory keeps both. A register-only change keeps `cfgAt` (`cfgAt_regs_only`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak.FlatMapFrame
set_option autoImplicit false

public section

theorem memOf_eq {s t : State} (hm : t.mem = s.mem) : memOf t = memOf s := by
  unfold memOf; rw [hm]

theorem el0ReadPA_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q) (hm : t.mem = s.mem) (q : BitVec 64) :
    el0ReadPA? t q = el0ReadPA? s q := by
  simp only [el0ReadPA?, hc q, memOf_eq hm]

theorem descDisjoint_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q) (hm : t.mem = s.mem)
    (h : DescDisjoint s) : DescDisjoint t := by
  intro x y C pa hC hpa
  rw [hc y] at hC
  rw [el0ReadPA_of_cfg hc hm x] at hpa
  rw [memOf_eq hm]
  exact h x y C pa hC hpa

theorem el0PAInjOn_of_cfg {s t : State} {S : BitVec 64 → Prop} (hc : ∀ q, cfgAt t q = cfgAt s q)
    (hm : t.mem = s.mem) (h : El0PAInjOn s S) : El0PAInjOn t S := by
  intro va hva va' pa h1 h2
  rw [el0ReadPA_of_cfg hc hm] at h1 h2
  exact h va hva va' pa h1 h2

theorem descDisjoint_of_regs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : DescDisjoint s) : DescDisjoint t :=
  descDisjoint_of_cfg (fun q => Translate.Proof.cfgAt_regs_only s t q hr) hm h

theorem el0PAInjOn_of_regs {s t : State} {S : BitVec 64 → Prop} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : El0PAInjOn s S) : El0PAInjOn t S :=
  el0PAInjOn_of_cfg (fun q => Translate.Proof.cfgAt_regs_only s t q hr) hm h

end

end IsaWitness.Std.Leak.FlatMapFrame
