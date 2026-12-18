/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.W11.Ram

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.EntryW11
open IsaWitness.Std IsaWitness.Release.L6.L3A
set_option autoImplicit false

/-- Joint satisfiability of the callee contract only. The measured VHE TCR has
TBI0 set, which gives a tagged alias of every written byte, contradicting
the current WriteNoAlias. Clear bit 37 for this witness. -/
def untagged := W11.st.regs.bank_BitVec_64 .TCR_EL2 &&& ~~~(1#64 <<< 37)

def initial (pc sp tls : BitVec 64) (g : Vector (BitVec 64) 31)
    (m : Std.ExtHashMap Nat (BitVec 8)) : State :=
  let r := { W11.st.regs with
    _PC := pc
    SP_EL0 := sp
    gpr := g
    bank_BitVec_64 := (W11.st.regs.bank_BitVec_64.set .TCR_EL2 untagged).set .TPIDR_EL0 tls }
  { W11.st with regs := r, mem := m }

end IsaWitness.Release.TwoRun.CalleeSummary.EntryW11
