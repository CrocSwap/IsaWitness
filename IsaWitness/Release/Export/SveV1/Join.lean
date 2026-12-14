/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.Forms.Export.SveV1.B
public import IsaWitness.Cycle.Export.SveV1.M
public import IsaWitness.ModelIface.Step.Export.SveV1.M
public import IsaWitness.UserView.Export.SveV1.V

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Leak
open IsaWitness.ModelIface.Decode.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

/- Historical only. LoadFacts.failed is SUSPECT-FALSE (D1213). Use TransferSuppliersV2. -/
/-- Trace obligations additional to the phase-zero supplier types. -/
structure TransferSuppliers (bytes : BytePrograms) : Prop
    extends Suppliers (inventory bytes) dataVATraceV3 where
  cycleTrace : CycleTraceFacts dataVATraceV3
  loadTrace : LoadTraceFacts dataVATraceV3
  storeTrace : StoreTraceFacts dataVATraceV3

theorem transferSuppliersOfFamilies {bytes : BytePrograms}
    (b : ByteFacts (inventory bytes)) (cy : CycleFacts (inventory bytes))
    (ld : LoadFacts dataVATraceV3) (st : StoreFacts dataVATraceV3)
    (ct : CycleTraceFacts dataVATraceV3) (lt : LoadTraceFacts dataVATraceV3)
    (wt : StoreTraceFacts dataVATraceV3) : TransferSuppliers bytes where
  routes := routes
  reg := registerFacts bytes
  bytes := b
  fold := foldFacts
  events := actualTrace
  view := sveViewFacts
  cycle := cy
  loads := ld
  stores := st
  cycleTrace := ct
  loadTrace := lt
  storeTrace := wt

theorem sameExecInput {s f g x y : State} {a b : __InstrEnc × BitVec 32} {w : BitVec 32}
    (left : ReachExec s f x a w) (right : ReachExec s g y b w) : x = y := by
  obtain ⟨_, ⟨_, _, _, _, _, a0, a1, a2, a3, a4⟩, a5, a6⟩ := left
  obtain ⟨_, ⟨_, _, _, _, _, b0, b1, b2, b3, b4⟩, b5, b6⟩ := right
  rw [a0] at b0
  cases b0
  rw [a1] at b1
  cases b1
  rw [a2] at b2
  cases b2
  rw [a3] at b3
  cases b3
  rw [a4] at b4
  cases b4
  rw [a5] at b5
  cases b5
  rw [a6] at b6
  cases b6
  rfl

/-- A full trace on an executed cycle identifies the same registered program and
decode state used by the concrete retirement, including its PMU event. -/
theorem TransferSuppliers.retiredWord {bytes : BytePrograms} (h : TransferSuppliers bytes)
    {real : Type} [SailReal real] {k : DeltaKey} {s t : State} {w : BitVec 32}
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (full : (dataVATraceV3 (t.events.extract s.events.size t.events.size).toList).length = 16) :
    t.regs.PSTATE.EL = EL0 ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧
        WordResult (inventory bytes k) w x ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t := by
  obtain ⟨el, observed, pc, drawn, f, x, u, v, reach, rest⟩ :=
    (fullTraceRetires h.cycleTrace h.loadTrace h.storeTrace start run).2 full
  obtain ⟨c, acc, fetch⟩ := start.fetch
  obtain ⟨_, _, _, pre | exec⟩ :=
    h.cycle real fetch start.matched start.aligned start.view k start.hit
  · rw [pre.1] at observed
    contradiction
  obtain ⟨_, _, _, _, reached, _, word, _⟩ := exec
  exact ⟨el, pc, drawn, f, x, u, v, reach, (sameExecInput reached reach) ▸ word, rest⟩

end IsaWitness.Std.SveV1
