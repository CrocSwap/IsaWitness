/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.ChosenView
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.HeapWit
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Summary
public import IsaWitness.Release.Export.TwoRunRegAgree
/-!
# `Release.TwoRun.CalleeSummary.DecRef.ExampleState`: `summary`'s `Pre` at an Example state

A state laid out as `Example` at the entry (`AtExample`, `InvFacts`) satisfies the `Pre` of
`summary Unit B`, given these facts:
- the GPRs, `SP` and `TLS` are `Example.M`'s;
- the reading's reads and the load windows see `Example.mem`;
- the translation and code facts of `Inv … 0` hold, with both code images;
- the EL0 view mirrors `mem` on `geom`.
`Ok` and `RetOk` come from `heapWit`'s `ok`/`ret` via `Ent.ok_withV` (the DecRef analogue of
C2's `Alloc.ExampleState`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
open IsaWitness.Release.Export.CalleeSummary.Alloc (tpidr)
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
set_option autoImplicit false
set_option maxRecDepth 20000

/-- A state laid out as `Example` at the entry. -/
structure AtExample (s : State) : Prop where
  gpr : s.regs.gpr = M.gpr
  sp : s.regs.SP_EL0 = SP
  tls : tpidr s = TLS
  rv : ReadingView (el0ReadByte? s) M (B + mapSlot)
  va : e.ViewAgree (el0ReadByte? s)

theorem chosen_eq {s : State} (h : AtExample s) : chosen B s = e.withV (el0ReadByte? s) := by
  rw [chosen_eq_of_view B s M h.gpr h.rv, h.sp, h.tls]
  rfl

/-- **`(chosen B s).Ok ∧ RetOk`** at a state laid out as `Example`. -/
theorem chosen_ok {s : State} (h : AtExample s) : (chosen B s).Ok ∧ (chosen B s).RetOk := by
  rw [chosen_eq h]
  exact ⟨Ent.ok_withV ok h.va, Ent.retOk_withV _ ret⟩

/-- The translation and code facts `Inv … 0` asks of the entry state itself. -/
structure InvFacts (s : State) : Prop where
  view : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? (seeReset s) q = el0ReadByte? s q
  codeDec : Step.CodeImg (seeReset s) (B + DecRef.entry) decLen imgDec
  codeMf : Step.CodeImg (seeReset s) (B + mfEntry) mfLen imgMf
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2, (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tlsR : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = TLS

/-- **`Inv (chosen B s) s 0 s`** at a state laid out as `Example` with its `InvFacts`. -/
theorem inv0 {s : State} (h : AtExample s) (hi : InvFacts s) : Inv (chosen B s) s 0 s := by
  rw [chosen_eq h]
  exact { gpr := h.gpr, sp := h.sp,
          sys := IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _,
          view := fun q hq => hi.view q hq.low, codeDec := hi.codeDec, codeMf := hi.codeMf,
          rdd := hi.rdd,
          wna := by rw [Ent.stores_withV]; exact hi.wna,
          wr := by rw [Ent.stores_withV]; exact hi.wr,
          nl := by rw [Ent.loads_withV]; exact hi.nl,
          cfg := fun _ => rfl, fgt := hi.fgt, tls := hi.tlsR,
          conds := ⟨fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun h => by omega⟩, fr := fun _ _ _ => rfl }

/-- **`PreAt Unit (B + mapSlot) (Local Unit)`** at a state laid out as `Example` whose EL0 view
mirrors `mem` on `geom`'s bytes. -/
theorem preAt {s : State} (h : AtExample s)
    (hm : IsaWitness.Release.TwoRun.CalleeSummary.Mirrors s mem (bytesOf' geom)) :
    IsaWitness.Release.Export.CalleeSummary.DecRef.PreAt Unit (B + mapSlot)
      (IsaWitness.Release.Export.CalleeSummary.DecRef.Local Unit) s := by
  refine ⟨geom, page, [], target, [other], (), owner, [otherRoot], mem, lowW, hm, ?_⟩
  have hM : machOf s mem = M := by
    show (⟨mem, s.regs.gpr⟩ : Mach) = ⟨mem, gpr⟩
    rw [show s.regs.gpr = gpr from h.gpr]
  rw [hM, h.sp, h.tls]
  exact local_

/-- **`summary Unit B`'s `Pre`** at a state laid out as `Example`. -/
theorem pre {s : State} (h : AtExample s) (hi : InvFacts s)
    (hm : IsaWitness.Release.TwoRun.CalleeSummary.Mirrors s mem (bytesOf' geom))
    (hel : s.regs.PSTATE.EL = 0#2)
    (hf : IsaWitness.Release.Export.CalleeSummary.Push.EntryFetch s) :
    (summary Unit B).Pre s :=
  ⟨preAt h hm, hel, hf, (chosen_ok h).1, (chosen_ok h).2, inv0 h hi⟩

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
