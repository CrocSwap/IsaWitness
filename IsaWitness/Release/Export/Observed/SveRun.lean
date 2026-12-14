/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Sve
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1
open IsaWitness.Std.Release IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Release.Observed.Sve
set_option autoImplicit false
@[expose] public noncomputable section

abbrev ZBank := Fin 32 → BitVec 2048
def zbank (s : State) : ZBank := fun j => s.regs._Z[j]

/-- The pre-read state follows the successful reads from the actual
    decode input. The preparation leaves the data and event stream
    untouched. A permutation need not respect the Sail walk order. -/
def activeCut (real : Type) [SailReal real] (imm : Bool) (s t : State) (w : BitVec 32)
    (i : Nat) (u z : State) (a : AccessDescriptor) : Prop :=
  let p := planOf s w false imm
  ∃ f x drawn, ∃ (v : State) (done rest : List Nat), ReachExec s f x drawn w ∧
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    v.regs = Register.SEE.set (loadKey imm).desc.see x.regs ∧ v.mem = x.mem ∧
    v.events = x.events ∧ (done ++ i :: rest).Perm p.lanes ∧
    Completed (fun j => Mem_read (p.va j) 1 a) done v u ∧ u.regs = v.regs ∧
    SveAbortTrace (p.va i) a v.regs z ∧ UserView.userEnd z = .ok () t

/-- Only the actual reported bank is varied, at a witnessed active data
    read. Other failed runs retain the nominal bank. -/
def run (real : Type) [SailReal real] (imm : Bool) (s t : State) (w : BitVec 32)
    (shown : ZBank) : Prop :=
  TransferStart (loadKey imm) s w ∧
  (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ t.regs.PSTATE.EL ≠ EL0 ∧
    ((shown = zbank t ∧ LoadFacts.entryZ s t) ∨
      (dataEntry s t w ∧
        (∃ i ∈ (planOf s w false imm).lanes, ∃ (u z : State) (a : AccessDescriptor),
          a.acctype = .AccessType_SVE ∧ a.read = true ∧ a.write = false ∧
          activeCut real imm s t w i u z a ∧
          Mem_read ((planOf s w false imm).va i) 1 a u =
            .error (.User (.Error_ExceptionTaken ())) z ∧ UserView.userEnd z = .ok () t) ∧
        banks (w.extractLsb' 0 5).toFin (zbank s) shown))

/-- Observed low slices for the retained BI/BR subset. -/
def report (w : BitVec 32) (a b : ZBank) (p1 ffr p1' ffr' : BitVec 16) : Prop :=
  banks (w.extractLsb' 0 5).toFin a b ∧ p1' = p1 ∧ ffr' = ffr

end
end IsaWitness.Release.Observed.Sve
