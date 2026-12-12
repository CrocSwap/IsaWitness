/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiFinishBase
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10.Ld1bRegistry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

/-- Active LD1B reaches the load at the original base after any required SP check. -/
theorem transfer_cut (x : Fields) (vl : Nat) (s : State)
    (m : BitVec (predicateSize vl)) (mask : pValue (pg x) (predicateSize vl) s.regs = m)
    (active : Mask.anyActive m 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) :
    ∃ (t : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧
      (finish x vl).run s =
        (load m (zt x) (predicateSize vl)
          (address x.imm4.toInt (predicateSize vl) (Bytes.base x.rn s.regs)) acc data init).run t := by
  obtain ⟨u,orig,init,data,acc,ur,um,ue,eq⟩ := finish_base x vl s m mask
  let k := transfer x m init data acc
  obtain ⟨t,tr,tm,te,go⟩ := sve_active_base x.rn (k orig) (.peek (Bytes.base x.rn) k) u
    (by rw [ur]; exact safe)
  have regs := tr.trans ur
  refine ⟨t,init,data,acc,regs,tm.trans um,te.trans ue,?_⟩
  rw [active] at eq
  refine eq.trans (go.trans ?_)
  change (k (Bytes.base x.rn t.regs)).run t = _
  rw [regs]
  rfl

end IsaWitness.Chip.GB10.Ld1bRegistry
end
