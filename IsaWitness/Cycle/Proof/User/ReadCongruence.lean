/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Cycle.Proof.User.ReadCongruence
set_option autoImplicit false

/-- Equal registers and physical memory yield identical EL0 flat byte reads everywhere. -/
theorem el0ReadByte_of_regs_mem
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {u s : State} (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (x : BitVec 64) : el0ReadByte? u x = el0ReadByte? s x := by
  have hc : cfgAt u x = cfgAt s x := ft.cfgAt_regs_only s u x hr
  have hmo : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hm]
  simp only [el0ReadByte?, hc, hmo, hm]

end IsaWitness.Cycle.Proof.User.ReadCongruence
