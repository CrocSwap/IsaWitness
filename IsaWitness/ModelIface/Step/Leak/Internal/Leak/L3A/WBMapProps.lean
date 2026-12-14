/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6MemFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

@[expose] public noncomputable section

/-! # L6 Lane L3A (M5): `WBMapProps` — `WBMap` frame transport across cfg/reg-preserving steps -/

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Leak

namespace IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false

theorem wbMap_of_cfg {s t : State} (hc : ∀ va, cfgAt t va = cfgAt s va)
    (hm : t.mem = s.mem) (hw : WBMap s) : WBMap t := by
  intro va c hcfg ac hnf hrw alt halt pa a ng gp hok
  rw [hc va] at hcfg
  have hmof : memOf t = memOf s := by unfold memOf; rw [hm]
  rw [hmof] at halt
  exact hw va c hcfg ac hnf hrw alt halt pa a ng gp hok

theorem wbMap_of_regs [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (hw : WBMap s) : WBMap t :=
  wbMap_of_cfg (fun va => hFT.cfgAt_regs_only s t va hr) hm hw

end IsaWitness.ModelIface.Step.Leak.L3A
