/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.SveV1.JV2
public import IsaWitness.Forms.Export.SveV1.B
public import IsaWitness.Release.Export.SveV1.B
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Cycle.Export.SveV1.M
public import IsaWitness.ModelIface.Step.Export.SveV1.M
public import IsaWitness.UserView.Export.SveV1.V

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Leak
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Decode.SveV1
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false

structure TransferSuppliersV2 : Prop
    extends SuppliersV2 (inventory bytePrograms) dataVATraceV3 where
  cycleTrace : CycleTraceFacts dataVATraceV3
  loadTrace : LoadTraceFacts dataVATraceV3
  storeTrace : StoreTraceFacts dataVATraceV3

theorem transferSuppliersV2 (cy : CycleFacts (inventory bytePrograms))
    (ld : LoadFactsV2 dataVATraceV3) (st : StoreFacts dataVATraceV3)
    (ct : CycleTraceFacts dataVATraceV3) (lt : LoadTraceFacts dataVATraceV3)
    (wt : StoreTraceFacts dataVATraceV3) : TransferSuppliersV2 where
  routes := routes
  reg := registerFacts bytePrograms
  bytes := byteStepFacts
  fold := foldFacts
  events := actualTrace
  view := sveViewFacts
  cycle := cy
  loads := ld
  stores := st
  cycleTrace := ct
  loadTrace := lt
  storeTrace := wt

theorem TransferSuppliersV2.failedLoad (h : TransferSuppliersV2) : LoadFacts.failedV2 :=
  h.loads.failed

theorem TransferSuppliersV2.rows (h : TransferSuppliersV2)
    {real : Type} [SailReal real] {k : DeltaKey} {s t : State} {w : BitVec 32}
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let tr := dataVATraceV3 (t.events.extract s.events.size t.events.size).toList
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va, 1, wr) ∧
      (if wr then k = .st1bBr ∨ k = .st1bBi else k = .ld1bBr ∨ k = .ld1bBi) :=
  byteRowsV2 h.cycleTrace h.loads h.loadTrace h.stores h.storeTrace start run

theorem TransferSuppliersV2.retiredWord (h : TransferSuppliersV2)
    {real : Type} [SailReal real] {k : DeltaKey} {s t : State} {w : BitVec 32}
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (full : (dataVATraceV3 (t.events.extract s.events.size t.events.size).toList).length = 16) :
    t.regs.PSTATE.EL = EL0 ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn f x u v, ReachExec s f x drawn w ∧
        WordResult (inventory bytePrograms k) w x ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
        retireEvent u = .ok () v ∧ userEnd v = .ok () t := by
  obtain ⟨el, _, pc, drawn, f, x, u, v, reach, rest⟩ :=
    (fullTraceRetires h.cycleTrace h.loadTrace h.storeTrace start run).2 full
  obtain ⟨c, acc, fetch⟩ := start.fetch
  have word := wordOfFamilies (registerFacts bytePrograms) byteStepFacts start.hit
    ((reachedReady fetch reach).1 k)
  exact ⟨el, pc, drawn, f, x, u, v, reach, word, rest⟩

end IsaWitness.Std.SveV1
