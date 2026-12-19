/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

@[expose] public noncomputable section

/-! # User Lane L3A (M5): `FlatMapFrame` — `DescDisjoint` and `El0PAInjOn` frame transport -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem memOf_eq {s t : State} (hm : t.mem = s.mem) : memOf t = memOf s := by
  unfold memOf; rw [hm]

theorem el0Write_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q)
    (hm : t.mem = s.mem) (q : BitVec 64) : el0Write? t q = el0Write? s q := by
  unfold el0Write?; rw [hc q, memOf_eq hm]

theorem el0WritePA_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q)
    (hm : t.mem = s.mem) (q : BitVec 64) : el0WritePA? t q = el0WritePA? s q := by
  unfold el0WritePA?; rw [el0Write_of_cfg hc hm q]

theorem el0ReadByte_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q)
    (hm : t.mem = s.mem) (q : BitVec 64) : el0ReadByte? t q = el0ReadByte? s q := by
  unfold el0ReadByte?; rw [hc q, memOf_eq hm, hm]

theorem descDisjoint_of_cfg {s t : State} (hc : ∀ q, cfgAt t q = cfgAt s q)
    (hm : t.mem = s.mem) (h : DescDisjoint s) : DescDisjoint t := by
  intro va1 va2 c2 pa1 hp hcfg reads res hw r hr
  rw [el0WritePA_of_cfg hc hm va1] at hp
  rw [hc va2] at hcfg
  rw [memOf_eq hm] at hw
  exact h va1 va2 c2 pa1 hp hcfg reads res hw r hr

theorem el0PAInjOn_of_cfg {s t : State} {P : BitVec 64 → Prop}
    (hc : ∀ q, cfgAt t q = cfgAt s q) (hm : t.mem = s.mem)
    (h : El0PAInjOn s P) : El0PAInjOn t P := by
  intro va1 va2 pa h1 h2 hp1 hp2
  rw [el0WritePA_of_cfg hc hm va1] at hp1
  rw [el0WritePA_of_cfg hc hm va2] at hp2
  exact h va1 va2 pa h1 h2 hp1 hp2

theorem descDisjoint_of_regs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : DescDisjoint s) : DescDisjoint t :=
  descDisjoint_of_cfg (fun q => hFT.cfgAt_regs_only s t q hr) hm h

theorem el0PAInjOn_of_regs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {P : BitVec 64 → Prop} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : El0PAInjOn s P) : El0PAInjOn t P :=
  el0PAInjOn_of_cfg (fun q => hFT.cfgAt_regs_only s t q hr) hm h

end IsaWitness.Cycle.Proof.User.Translation
