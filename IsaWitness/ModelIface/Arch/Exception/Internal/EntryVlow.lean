/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbAssembly
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.MzKeep
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySaveFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved

/-! # A40: exception entry keeps the low 128 bits of every Z register

The receipt (`Iesb.Receipt`) lets the SVE footprint change the whole Z bank. Only
`MaybeZeroSVEUppers` writes Z on
the ordinary entry path, and it keeps bits 0..127 (`mz_keeps_v`). Every other segment is framed by a
footprint with
no Z location, so the low 128 bits of each `Z[i]` (the AArch64 `V[i]`) at the entered state are
those of the
pre-state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 30000

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

theorem z_of_restore {fp : Footprint} (i : Fin 32) (hd : ∀ l ∈ fp, overlap (.z i) l = false) {a b :
    Regs}
    (h : Footprint.restore fp a b = a) : b._Z[i] = a._Z[i] := by
  have e := copy_restore_comm hd b a b
  rw [h, copy_self, h] at e
  have := congrArg (fun r : Regs => r._Z[i]) e
  simpa [Loc.copy] using this

theorem noZ_of_all (fp : Footprint) (h : fp.all (fun l =>
    (List.finRange 32).all fun i => !overlap (.z i) l) = true)
    (i : Fin 32) : ∀ l ∈ fp, overlap (.z i) l = false := by
  intro l hl
  have h1 := List.all_eq_true.mp h l hl
  have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
  simpa using h2

set_option maxHeartbeats 4000000 in
theorem report_noZ (el : BitVec 2) (hel : el ≠ 0#2) (i : Fin 32) :
    ∀ l ∈ reportFootprint el, overlap (.z i) l = false := by
  rcases el_cases el hel with rfl | rfl | rfl <;> exact noZ_of_all _ (by decide) i

set_option maxHeartbeats 4000000 in
theorem save_noZ (el : BitVec 2) (hel : el ≠ 0#2) (i : Fin 32) :
    ∀ l ∈ saveFootprint el, overlap (.z i) l = false := by
  rcases el_cases el hel with rfl | rfl | rfl <;> exact noZ_of_all _ (by decide) i

set_option maxHeartbeats 4000000 in
theorem post_noZ (i : Fin 32) : ∀ l ∈ postFootprint, overlap (.z i) l = false :=
  noZ_of_all _ (by decide) i

/-- A segment framed by a Z-free footprint keeps every Z register. -/
theorem seg_keeps_z {α : Type} {fp : Footprint} (hp : fp.Pairwise (fun l l' =>
    overlap l l' = false))
    (hz : ∀ i : Fin 32, ∀ l ∈ fp, overlap (.z i) l = false) {act : SailM α}
    (hfr : Preserves (fun s : State => fp.restore default s.regs) act) {a b : State} {x : α}
    (h : act a = .ok x b) (i : Fin 32) : b.regs._Z[i] = a.regs._Z[i] := by
  have e := hfr a
  rw [h] at e
  exact z_of_restore i (hz i) (restore_of_proj fp hp default a.regs b.regs e)

theorem regs_keeps_z {α : Type} {act : SailM α} (hfr : Preserves (fun s : State => s.regs) act) {a b
    : State} {x : α}
    (h : act a = .ok x b) (i : Fin 32) : b.regs._Z[i] = a.regs._Z[i] := by
  have e := hfr a
  rw [h] at e
  exact congrArg (fun r : Regs => r._Z[i]) e

/-- The cut form: from the cuts of `takeException_cuts`, the low 128 bits of each `Z[i]` are kept.
  -/
theorem vlow_of_cuts (el : BitVec 2) (hel : el ≠ 0#2) (rec : ExceptionRecord) (ret : BitVec 64) (off
    : Int)
    (s s2 u : State) (vo : Int) (u3 : State) (spsr : BitVec 64) (u3' : State) (rec' :
        ExceptionRecord)
    (u4 u5 u6 : State) (h2 : s2.regs = s.regs) (hmz : MaybeZeroSVEUppers el s2 = .ok () u)
    (hvo : voBlock el off u = .ok vo u3) (hsp : spsrBlock el rec u3 = .ok spsr u3')
    (h4 : seg4pre el rec' ret vo u3' = .ok () u4)
    (h5 : head5 el rec' ret off false false vo spsr u4 = .ok () u5)
    (h6 : post5 el rec' ret off false false vo spsr u5 = .ok () u6) (i : Fin 32) :
    (u6.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  have z6 := seg_keeps_z postFootprint_pairwise post_noZ (Iesb.post5_post el rec' ret off vo spsr)
      h6 i
  have z5 := seg_keeps_z (saveFootprint_pairwise el hel) (save_noZ el hel)
    (head5_save el hel rec' ret off false vo spsr) h5 i
  have z4 := seg_keeps_z (reportFootprint_pairwise el hel) (report_noZ el hel)
    (Iesb.seg4pre_frame el hel rec' ret vo) h4 i
  have z3 := regs_keeps_z (spsrBlock_regs el rec) hsp i
  have z2 := regs_keeps_z (voBlock_regs el off) hvo i
  rw [z6, z5, z4, z3, z2, mz_keeps_v el s2 u hmz i, h2]

/-- **A40, ordinary entry context.** -/
theorem takeException_vlow (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s
    : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) (i : Fin 32) :
    (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  obtain ⟨s2, u, vo, u3, spsr, u3', rec', u4, u5, u6, h2, hmz, hvo, hsp, -, h4, h5, h6, ht, -, -⟩ :=
    takeException_cuts el rec ret off s hc hq e t h
  rw [ht]
  exact vlow_of_cuts el hc.el_ne0 rec ret off s s2 u vo u3 spsr u3' rec' u4 u5 u6 h2 hmz hvo hsp h4
      h5 h6 i

/-- **A40, IESB-inclusive entry context** (the context of `Iesb.TakeExceptionObserved`). -/
theorem takeException_vlow_iesb (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off :
    Int) (s : State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) (i : Fin 32) :
    (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ := Iesb.takeException_segment el rec ret off s t hc hq e h
  have path : EntrySeg2 el rec ret off s e w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2, u, vo, u3, spsr, u3', rec', u4, u5, u6, h2, hmz, hvo, hsp, -, h4, h5, h6, hw, -, -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq e w path
  have ht : t.regs = w.regs := congrArg Prod.fst same
  rw [ht, hw]
  exact vlow_of_cuts el hc.el_ne0 rec ret off s s2 u vo u3 spsr u3' rec' u4 u5 u6 h2 hmz hvo hsp h4
      h5 h6 i

end

end IsaWitness.Std.Exception
