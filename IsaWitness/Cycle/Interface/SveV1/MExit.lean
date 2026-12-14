/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.M

@[expose] public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Exceptional byte transfer. A preemption or gate failure has no data rows.
For a fault within the loop, the pending lane is outside the visible prefix. -/
def TransferFault (trace : VATrace) (s t : State) (p : BytePlan) (store : Bool) : Prop :=
  Observed trace s t p store [] ∨
  ∃ done i rest, p.lanes = done ++ i :: rest ∧ Observed trace s t p store done

open Cycle UserView Exception.SvcDecode

def Quiet (trace : VATrace) (s t : State) : Prop :=
  ∃ δ, t.events.toList = s.events.toList ++ δ ∧ trace δ = []

def RegisterKey : DeltaKey → Prop
  | .cntb | .dup | .ptrue | .whilelo => True
  | _ => False

/-- Companion to CycleFacts. Distinguish preemption from execution and preserve
the actual decoded, retirement and user-end states on an EL0 return. -/
structure CycleTraceFacts (trace : VATrace) : Prop where
  preempt : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32} {k},
    TransferStart k s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    cycleA64Word s = none → Quiet trace s t
  register : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32} {k},
    RegisterKey k → TransferStart k s w →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t → Quiet trace s t
  retire : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32} {k},
    TransferStart k s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL = EL0 →
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t

end IsaWitness.Std.SveV1
