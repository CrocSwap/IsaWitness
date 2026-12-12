module
public import IsaWitness.Std.Release.Premises.OtherExceptionClass
public import IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
namespace IsaWitness.Std.Release
set_option autoImplicit false

public theorem esrValue_class (q : EntryQ) (rec : ExceptionRecord) :
    ((esrValue q rec).toNat >>> 26) % 64 = (BitVec.ofInt 6 q.ec).toNat := by
  have eq : (esrValue q rec).extractLsb' 26 6 = BitVec.ofInt 6 q.ec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [esrValue, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | rw [decide_eq_true (by omega)]
    simp [show 26 + i - 25 - 1 = i by omega]
  rw [← eq]
  rfl

private theorem receipt_ne_svc {s t : State} {cls : ExceptionClass} {el : BitVec 2}
    {rec : ExceptionRecord} {off : Int} {q : EntryQ}
    (level : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (cl : cls = ExceptionClass.ofException rec.exceptype)
    (ht : t.regs.PSTATE.EL = el) (reads : q.Reads el rec off s)
    (esr : reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec)
    (hn : cls ≠ .svc) (hi : cls ≠ .irq) (hf : cls ≠ .fiq) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 0x15 := by
  have ni : rec.exceptype ≠ .Exception_IRQ := by intro e; apply hi; rw [cl,e]; rfl
  have nf : rec.exceptype ≠ .Exception_FIQ := by intro e; apply hf; rw [cl,e]; rfl
  have ns : rec.exceptype ≠ .Exception_SupervisorCall := by intro e; apply hn; rw [cl,e]; rfl
  have rep : reports rec = true := by
    unfold reports
    generalize rec.exceptype = e at ni nf ⊢
    cases e <;> first | rfl | exact absurd rfl ni | exact absurd rfl nf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have bounds : 0 ≤ q.ec ∧ q.ec < 64 ∧ q.ec ≠ 21 := by
    unfold entryExc at ok
    split at ok
    · exact non_svc_ec (e := .Exception_DataAbort) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) ok
    · exact non_svc_ec ns ni nf ok
  have bank : Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [ht]
    rcases level with rfl | rfl | rfl <;> rfl
  rw [bank, esr rep, esrValue_class, BitVec.toNat_ofInt]
  omega

public theorem entryEsr_ne_svc {s t : State} {extra : Footprint} {cls : ExceptionClass}
    (h : ExceptionOutcomeFrom extra cls s t) (hn : cls ≠ .svc) (hi : cls ≠ .irq) (hf : cls ≠ .fiq) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 0x15 := by
  obtain ⟨_, _, _, _, level, cl, ht, ⟨_, _, reads, _, _, _, _, esr, _⟩, _⟩ := h
  exact receipt_ne_svc level cl ht reads esr hn hi hf

public theorem entryEsr_ne_svc_taken {s t : State} {extra : Footprint} {cls : ExceptionClass}
    (h : ExceptionOutcomeTaken extra cls s t) (hn : cls ≠ .svc) (hi : cls ≠ .irq) (hf : cls ≠ .fiq) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 0x15 := by
  obtain ⟨_, _, _, _, level, cl, ht, ⟨_, _, reads, _, _, _, _, esr, _⟩, _⟩ := h
  exact receipt_ne_svc level cl ht reads esr hn hi hf

end IsaWitness.Std.Release
