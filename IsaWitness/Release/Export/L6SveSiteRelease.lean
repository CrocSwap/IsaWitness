/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SveSelectedSafe
public import IsaWitness.Release.Export.SveV1.V.Writes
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

variable {real : Type} [SailReal real] {s t : State} {base : Nat}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem changedDestination (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (∀ i : Fin 31, t.regs.gpr[i.val] ≠ s.regs.gpr[i.val] → k = .cntb ∧ i.val = 6) ∧
    (∀ i : Fin 16, t.regs._P[i] ≠ s.regs._P[i] → k = .whilelo ∧
      i.val = (w.extractLsb' 0 4).toNat) ∧
    (∀ i : Fin 32, t.regs._Z[i] ≠ s.regs._Z[i] → k = .ld1bBi ∧
      i.val = (w.extractLsb' 0 5).toNat) := by
  obtain ⟨g, cg, cp, cz, p, z⟩ := siteWrites H matched aligned view site ok user
  refine ⟨?_, ?_, ?_⟩
  · intro i diff
    exact ⟨Classical.byContradiction fun n => diff (by rw [cg n]),
      Classical.byContradiction fun n => diff (g i n)⟩
  · intro i diff
    exact ⟨Classical.byContradiction fun n => diff (by rw [cp n]),
      Classical.byContradiction fun n => diff (p i n)⟩
  · intro i diff
    exact ⟨Classical.byContradiction fun n => diff (by rw [cz n]),
      Classical.byContradiction fun n => diff (z i n)⟩

theorem singleDestination (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    (∀ (i : Fin 31) (j : Fin 31), i ≠ j → t.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      t.regs.gpr[j.val] = s.regs.gpr[j.val]) ∧
    (∀ (i : Fin 31) (j : Fin 16), t.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      t.regs._P[j] = s.regs._P[j]) ∧
    (∀ (i : Fin 31) (j : Fin 32), t.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      t.regs._Z[j] = s.regs._Z[j]) ∧
    (∀ (i : Fin 16) (j : Fin 16), i ≠ j → t.regs._P[i] ≠ s.regs._P[i] →
      t.regs._P[j] = s.regs._P[j]) ∧
    (∀ (i : Fin 16) (j : Fin 32), t.regs._P[i] ≠ s.regs._P[i] →
      t.regs._Z[j] = s.regs._Z[j]) ∧
    (∀ (i : Fin 32) (j : Fin 32), i ≠ j → t.regs._Z[i] ≠ s.regs._Z[i] →
      t.regs._Z[j] = s.regs._Z[j]) := by
  obtain ⟨g, p, z⟩ := changedDestination H matched aligned view site ok user
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j neq hi
    exact Classical.byContradiction fun hj =>
      neq (Fin.ext ((g i hi).2.trans (g j hj).2.symm))
  · intro i j hi
    apply Classical.byContradiction
    intro hj
    have bad := (g i hi).1.symm.trans (p j hj).1
    cases bad
  · intro i j hi
    apply Classical.byContradiction
    intro hj
    have bad := (g i hi).1.symm.trans (z j hj).1
    cases bad
  · intro i j neq hi
    exact Classical.byContradiction fun hj =>
      neq (Fin.ext ((p i hi).2.trans (p j hj).2.symm))
  · intro i j hi
    apply Classical.byContradiction
    intro hj
    have bad := (p i hi).1.symm.trans (z j hj).1
    cases bad
  · intro i j neq hi
    exact Classical.byContradiction fun hj =>
      neq (Fin.ext ((z i hi).2.trans (z j hj).2.symm))

theorem siteRelease (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
    (cycleA64Word s = none →
    t.regs.PSTATE.EL ≠ EL0 ∧ BttNotReset t.regs ∧
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt { entrySub with spe := entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) ∧
    (t.regs.PSTATE.EL = EL0 → t.regs._PC = s.regs._PC + 4#64 ∧
      (∀ i : Fin 31, i.val ≠ 6 → t.regs.gpr[i.val] = s.regs.gpr[i.val]) ∧
      (k ≠ .cntb → t.regs.gpr = s.regs.gpr) ∧
      (k ≠ .whilelo → t.regs._P = s.regs._P) ∧
      (k ≠ .ld1bBi → t.regs._Z = s.regs._Z)) ∧
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    let retired := cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
      WordResult (inventory bytePrograms k) w x ∧
      ∃ a b, decode x = .ok () a ∧ retireEvent a = .ok () b ∧ userEnd b = .ok () t
    let exceptional :=
      (∃ req, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) ∨
      (cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
        WordResult (inventory bytePrograms k) w x ∧ ∃ ex a, decode x = .error (.User ex) a ∧
          ((IsExceptionTaken ex = true ∧ userEnd a = .ok () t) ∨
           (ex = .Error_Undefined () ∧ execHandler drawn.1 drawn.2 ex a =
             .error (.User (.Error_ExceptionTaken ())) t)))
    (t.regs.PSTATE.EL = EL0 ↔ retired) ∧
      (t.regs.PSTATE.EL ≠ EL0 ↔ exceptional) ∧ ¬ (retired ∧ exceptional) := by
  have hit := libcHit site
  obtain ⟨t, ok, _⟩ := sveCycleFacts real H matched aligned view k hit
  refine ⟨t, ok, preempted H matched aligned view ok, ?_,
    selectedIff H matched aligned view hit ok⟩
  intro user
  obtain ⟨g, cg, cp, cz, _⟩ := siteWrites H matched aligned view site ok user
  exact ⟨(selectedRetire H matched aligned view hit ok user).2.1, g, cg, cp, cz⟩

end IsaWitness.Std.SveV1
