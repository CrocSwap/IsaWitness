/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.OkView
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ChosenView
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.HeapWit
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Summary
public import IsaWitness.Release.Export.TwoRunRegAgree
/-! N-W1 for C2 (boss D2471/D2472, ct0): the machine part of `summary`'s `Pre` at a concrete
entry `State` laid out as `Example` (registers, TLS, and the load windows' bytes), at `Example.e`'s
load base. `chosen bE s` is then `Example.e` with `s`'s view (`chosen_eq_of_view`), so its `Ok` and
`RetOk` are `Example.ok`/`ret` transferred (`Ent.ok_withV`), and `Inv … 0` reduces to the state's
own translation/code facts (`InvFacts`), which the concrete state discharges by decision. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Alloc (Warm)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
open IsaWitness.Release.Export.CalleeSummary.Alloc (tpidr)
set_option autoImplicit false

/-- `Example.e`'s load base. -/
abbrev bE : BitVec 64 := 0xaaaad5a40000#64

/-- A state laid out as `Example` at the entry: `Example.M`'s registers, `SP`, `TLS`, and its
bytes on the reading's and the trace's load windows. -/
structure AtExample (s : State) : Prop where
  gpr : s.regs.gpr = M.gpr
  sp : s.regs.SP_EL0 = SP
  tls : tpidr s = TLS
  rv : ReadingView (el0ReadByte? s) M (tpidr s)
  va : e.ViewAgree (el0ReadByte? s)

/-- Replacing a reading's view is reading with the new view (no unfolding of the byte map). -/
theorem reading_withV (M' : Mach) (sp tls : BitVec 64) (V V' : BitVec 64 → Option (BitVec 8))
    (b : BitVec 64) : (reading M' sp tls V b).withV V' = reading M' sp tls V' b := rfl

theorem chosen_eq {s : State} (h : AtExample s) : chosen bE s = e.withV (el0ReadByte? s) := by
  rw [chosen_eq_of_view bE s M h.gpr h.rv, h.sp, h.tls]
  show _ = (reading M SP TLS (fun x => some (mem x)) bE).withV _
  exact (reading_withV M SP TLS _ _ bE).symm

/-- **`(chosen bE s).Ok ∧ RetOk`** at a state laid out as `Example`. -/
theorem chosen_ok {s : State} (h : AtExample s) : (chosen bE s).Ok ∧ (chosen bE s).RetOk := by
  rw [chosen_eq h]
  exact ⟨Ent.ok_withV ok h.va, Ent.retOk_withV _ ret⟩

/-- The translation and code facts `Inv … 0` asks of the entry state itself. -/
structure InvFacts (s : State) : Prop where
  view : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? (seeReset s) q = el0ReadByte? s q
  code : Step.CodeImg (seeReset s) e.pc0 codeLen img
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2, (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tlsR : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = TLS

/-- **`Inv (chosen bE s) s 0 s`** at a state laid out as `Example` with its `InvFacts`. -/
theorem inv0 {s : State} (h : AtExample s) (hi : InvFacts s) : Inv (chosen bE s) s 0 s := by
  rw [chosen_eq h]
  exact { gpr := h.gpr, sp := h.sp,
          sys := IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _,
          view := fun q hq => hi.view q hq.low, code := hi.code, rdd := hi.rdd,
          wna := by rw [Ent.stores_withV]; exact hi.wna,
          wr := by rw [Ent.stores_withV]; exact hi.wr,
          nl := by rw [Ent.loads_withV]; exact hi.nl,
          cfg := fun _ => rfl, fgt := hi.fgt, tls := hi.tlsR, fr := fun _ _ _ => rfl }

/-- **`PreAt Unit Warm`** at a state laid out as `Example` whose EL0 view mirrors `mem` on
`geom`'s bytes. -/
theorem preAt {s : State} (h : AtExample s)
    (hm : IsaWitness.Release.TwoRun.CalleeSummary.Mirrors s mem (bytesOf' geom)) :
    IsaWitness.Release.Export.CalleeSummary.Alloc.PreAt Unit Warm s := by
  refine ⟨geom, owner, [aliasSlot], page, [], spec, mem, lowW, hm, ?_⟩
  have hM : machOf s mem = M := by
    show (⟨mem, s.regs.gpr⟩ : Mach) = ⟨mem, gpr⟩
    rw [show s.regs.gpr = gpr from h.gpr]
  rw [hM, h.sp, h.tls]
  exact warm

/-- **`summary Unit bE`'s `Pre`** at a state laid out as `Example`. -/
theorem pre {s : State} (h : AtExample s) (hi : InvFacts s)
    (hm : IsaWitness.Release.TwoRun.CalleeSummary.Mirrors s mem (bytesOf' geom))
    (hel : s.regs.PSTATE.EL = 0#2)
    (hf : IsaWitness.Release.Export.CalleeSummary.Push.EntryFetch s) :
    (summary Unit bE).Pre s :=
  ⟨preAt h hm, hel, hf, (chosen_ok h).1, (chosen_ok h).2, inv0 h hi⟩

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
