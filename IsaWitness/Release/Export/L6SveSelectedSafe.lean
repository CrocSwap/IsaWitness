/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SveSelectedOutcome
public import IsaWitness.Release.Export.L6SveTop
public import IsaWitness.Release.Export.L6SveReady
public import IsaWitness.Release.Export.SveV1.B
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.ModelIface.Step.Export.HalfA4
public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem reachedSafe {f x : State} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value) :
    select w none = some (.extra k) ∧ WordResult (inventory bytePrograms k) w x ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
    KeepsBtt (__TopLevel (real := real) ()) s := by
  have sel := (fetchQuery hit).1
  obtain ⟨t, top, kept, _⟩ := reachedOutcome (real := real) H matched reach hit
  refine ⟨sel, selectedWord sel ((reachedReady H reach).1 k), ?_, ?_, ?_⟩
  · unfold NoME
    rw [top]
    rfl
  · intro b u
    rw [top]
    exact fun h => by cases h
  · intro _
    rw [top]
    exact kept

theorem selectedAfterPoll {req : InterruptReq} {s0 s1 : State}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (draw : cycleDraws s = .ok req s0) (poll : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value) :
    select w none = some (.extra k) ∧
      (∃ drawn f x t, ReachExec s f x drawn w ∧ WordResult (inventory bytePrograms k) w x ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
        RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) ∧
      NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
      KeepsBtt (__TopLevel (real := real) ()) s := by
  obtain ⟨drawn, f, x, reach⟩ := observedReach H ((observedView H draw poll aligned).mpr view)
  obtain ⟨sel, word, safe⟩ := reachedSafe (real := real) H matched reach hit
  obtain ⟨t, top, _, exit, _⟩ := reachedOutcome (real := real) H matched reach hit
  exact ⟨sel, ⟨drawn, f, x, t, reach, word, top, exit⟩, safe⟩

theorem fetchReleaseAt {f x : State} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) {floor : Option Int}
    (adm : ∃ j, active w floor j = true) :
    ∃ j, select w floor = some (.extra j) ∧
      SelectedRelease j floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨j, h⟩ := adm
  obtain ⟨hit, rank⟩ := activeHit h
  have sel := selectIff.mpr ⟨hit, rank⟩
  exact ⟨j, sel, (selectedAtReach H matched reach hit).1, hit, rank,
    selectedWord sel ((reachedReady H reach).1 j)⟩

theorem libcHit {pc : Nat} (site : (pc, w, k) ∈ Libc.sites) :
    w &&& k.desc.mask = k.desc.value :=
  maskOfSelection (Libc.selectedAt site)

theorem pollAndCycle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs) :
    (∃ req t, cycleDraws s = .ok req s ∧
      (TakePendingInterrupts req s = .ok false t ∨
       TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t)) ∧
    (s.regs._PC.toNat % 4 = 0 → fetchWord? s s.regs._PC = some w →
      ∀ pc, (pc, w, k) ∈ Libc.sites → CycleResult real (inventory bytePrograms) k s w) :=
  ⟨matchedPoll H matched, fun aligned view _ site =>
    sveCycleFacts real H matched aligned view k (libcHit site)⟩

end IsaWitness.Std.SveV1
