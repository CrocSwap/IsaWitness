/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Stores
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Reading
/-! Exact rooted post for each low entry reading. The selected page stays first.
The owner word at +0 is framed independently of the contents of that word. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false

/-- The entry data read from `s`, at load base `b` (D2440). -/
def chosen (b : BitVec 64) (s : State) : Ent :=
  reading (machOf s (fun x => (el0ReadByte? s x).getD 0#8)) s.regs.SP_EL0 (tpidr s)
    (el0ReadByte? s) b

def AllocatedX (α : Type) (s t : State) : Prop :=
  ∀ (heap : Heap α) (root : Root) (caller : List Root) (pg : Page) (rest : List Page)
    (spec : ScalarCtor α) (m : ByteMap),
    LowVAs (bytesOf' heap) → Mirrors s m (bytesOf' heap) →
    Entry heap root caller pg rest spec (machOf s m) s.regs.SP_EL0 (tpidr s) →
    ∃ tail, pg.active = t.regs.gpr[0] :: tail ∧
      let heap' := heap.allocateAtHead pg rest t.regs.gpr[0] tail spec
      let m' := warmMap (machOf s m) s.regs.SP_EL0 (tpidr s)
      LowVAs (bytesOf' heap') ∧ Mirrors t m' (bytesOf' heap') ∧
      heap'.Related (machOf t m') ∧ readLE m' pg.base 8 = readLE m pg.base 8 ∧
      heap.nextObject ∉ heap.cells.map Cell.id ∧
      (∀ c, c ∈ heap.cells → c ∈ heap'.cells) ∧
      (∀ r, r ∈ caller → r ∈ heap'.roots)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
