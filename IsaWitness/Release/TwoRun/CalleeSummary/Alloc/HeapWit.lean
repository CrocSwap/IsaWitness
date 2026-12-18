/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ExampleOk
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Post
/-! Heap-level joint witness. This checks a caller's pre-existing live object,
its alias on the stack, the warm guard, all nine load bindings, and the exact
post-heap. The caller supplies the Sail translation and execution context. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Alloc (Warm)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false

private theorem applyCert {H : Heap Unit} {r : Root} {rs : List Root} {p : Page}
    {c : ScalarCtor Unit} {m : Mach} {sp tls b : BitVec 64} {g : Vector (BitVec 64) 31}
    (he : IsaWitness.Release.Export.CalleeSummary.Alloc.Entry H r rs p [] c m sp tls)
    (ha : p.active = [b]) (hs : 32 ≤ sp.toNat) (ho : g[0] = b)
    (hg : ∀ i : Fin 31, IsaWitness.Release.Export.CalleeSummary.Alloc.Stable i →
      g.get i = m.gpr.get i) :
    (H.allocateAtHead p [] b [] c).Related ⟨warmMap m sp tls, g⟩ :=
  certificate he ha hs rfl ho hg

theorem heapWit :
    Warm geom owner [aliasSlot] page [] spec M SP TLS ∧
    LowVAs (bytesOf' geom) ∧ e.Ok ∧ e.RetOk ∧
    live ∈ geom.cells ∧ live.phase = .live () ∧ aliasSlot ∈ geom.roots ∧
    aliasSlot.location = .slot SAVED ∧ readLE mem PG 8 = TLS ∧
    (e.gAt 27)[0] = B1 ∧
    let after := geom.allocateAtHead page [] B1 [] spec
    let bytes := warmMap M SP TLS
    after.Related ⟨bytes, e.gAt 27⟩ ∧ LowVAs (bytesOf' after) ∧
    readLE bytes PG 8 = TLS ∧ readLE bytes SAVED 8 = B2 ∧
    (∀ x, bytesOf' after x → e.viewAt 27 x = some (bytes x)) := by
  have a : page.active = B1 :: [] := rfl
  have ho : readLE mem PG 8 = TLS := by decide +kernel
  have out : (e.gAt 27)[0] = B1 := by rw [e.g27_0]; decide +kernel
  refine ⟨warm, lowW, ok, ret, List.mem_cons_self, rfl, by simp [geom], rfl, ho, out,
    applyCert (g := e.gAt 27) warm.1 a (by decide) out ?_,
    fun _ hx => lowW _ (bytes_after warm.1 a hx),
    (owner_frame warm.1 a (by decide)).trans ho, by decide +kernel,
    fun _ _ => mirror27 ok rfl⟩
  intro i hi
  exact e.g27_hi i.val hi.1 i.isLt

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
