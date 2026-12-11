/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Outcome
import IsaWitness.Std.Model.Agree

/-!
# S3 write side (a): receipt transport with `TakenMem` memory

`receipt_transport_gen` with its memory premises (`e.mem = s.mem`, `e.tags = s.tags`) replaced by `TakenMem s e`:
an observed entry from `e`, run after the instruction's writes, is a `ReceiptMem TakenMem` receipt measured from the
instruction's start `s`. The entry's own queries depend on registers only (`reads_transport`), and the entry keeps
memory and tags, so `TakenMem s e` carries to the entry's end state.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Cycle

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false

public section

/-- `TakenMem s _` depends on the later state through its memory and tags only. -/
theorem takenMem_congr {s e t : State} (hm : t.mem = e.mem) (ht : t.tags = e.tags) (h : TakenMem s e) :
    TakenMem s t := by
  have hmo : Translate.memOf t = Translate.memOf e := by unfold Translate.memOf; rw [hm]
  unfold TakenMem at h ⊢
  rw [hm, ht, hmo]
  exact h

/-- **Receipt transport, `TakenMem` memory.** As `receipt_transport_gen`, with `e`'s memory related to `s`'s by
`TakenMem` instead of equal: the transported receipt's memory clause is `TakenMem s t`. -/
theorem receiptMem_transport (X : Footprint)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (hel : el ≠ 0#2) (s e t : State)
    (hdisj : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).Pairwise Disj)
    (hnodup : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).Nodup)
    (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : TakenMem s e)
    (h : Receipt entrySub el rec ret off e t) :
    ReceiptMem TakenMem { entrySub with spe := entrySub.spe ++ X } el rec ret off s t := by
  -- the strict transport, to `s` with `e`'s memory and tags; then move the queries to `s` itself
  have hS := receipt_transport_gen X el rec ret off hel { s with mem := e.mem, tags := e.tags } e t hdisj hnodup
    ha64 hview hregs rfl rfl h
  have ht := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h7, h8⟩ := ht
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, -, -⟩ := hS
  have hself : Agree entryReadLocs s.regs s.regs := fun l _ => by
    simpa [Footprint.restore] using Exception.restore_self [l] s.regs
  unfold ReceiptMem
  exact ⟨q, d, reads_transport_agree q el rec off hel s { s with mem := e.mem, tags := e.tags } ha64 hself hR,
    h1, h2, h3, h4, h5, h6, takenMem_congr h7 h8 hmem⟩

/-- **The relaxed S3 outcome from an observed entry.** An entry from `e` (EL1/EL2, landing at `el`, with its FAR
conjunct) after writes that left `TakenMem s e` is an `ExceptionOutcomeTaken X` measured from `s`. -/
theorem exceptionOutcomeTaken_of_entry (X : Footprint) (cls : Cycle.ExceptionClass)
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s e t : State) (hcls : cls = Cycle.ExceptionClass.ofException rec.exceptype)
    (hEL : t.regs.PSTATE.EL = el)
    (hfar : reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress)
    (hdisj : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).Pairwise Disj)
    (hnodup : (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).Nodup)
    (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : TakenMem s e)
    (h : Receipt entrySub el rec ret off e t) :
    ExceptionOutcomeTaken X cls s t := by
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  exact ⟨el, rec, ret, off, hel.elim .inl (fun h => .inr (.inl h)), hcls, hEL,
    receiptMem_transport X el rec ret off hne s e t hdisj hnodup ha64 hview hregs hmem h, hfar⟩

end

end IsaWitness.Std.Exception.Iesb
