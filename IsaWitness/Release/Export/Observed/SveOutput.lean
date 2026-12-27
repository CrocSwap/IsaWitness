/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.SveRun
public import IsaWitness.Release.Export.Observed.SveRows
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1
namespace IsaWitness.Release.Observed.Sve
set_option autoImplicit false
public section
variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32}

theorem liftBI (st : TransferStart (loadKey true) s w)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (above : t.regs.PSTATE.EL ≠ EL0) : run real true s t w (zbank t) :=
  ⟨st,hc,above,.inl ⟨rfl,sailImmediate.failed real st hc above⟩⟩

theorem liftBoth {tr : VATrace} (h : LoadFactsV2 tr) (imm : Bool)
    (st : TransferStart (loadKey imm) s w)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (above : t.regs.PSTATE.EL ≠ EL0) : run real imm s t w (zbank t) :=
  ⟨st,hc,above,.inl ⟨rfl,h.failed real imm st hc above⟩⟩

theorem difference {imm : Bool} {b : ZBank} (h : run real imm s t w b)
    {j : Fin 32} (ne : (b j).extractLsb' 0 128 ≠ (s.regs._Z[j]).extractLsb' 0 128) :
    dataEntry s t w ∧ j = (w.extractLsb' 0 5).toFin ∧
    ∃ i ∈ (planOf s w false imm).lanes, ∃ (u z : State) (a : AccessDescriptor),
      a.acctype = .AccessType_SVE ∧ a.read = true ∧ a.write = false ∧
      activeCut real imm s t w i u z a ∧
      Mem_read ((planOf s w false imm).va i) 1 a u =
        .error (.User (.Error_ExceptionTaken ())) z ∧ UserView.userEnd z = .ok () t := by
  rcases h.2.2.2 with ⟨rfl,orig⟩ | ⟨data,read,ag⟩
  · exact (ne (orig j).1).elim
  exact ⟨data,Classical.byContradiction fun no => ne ((ag j).1 no),read⟩

end
end IsaWitness.Release.Observed.Sve
