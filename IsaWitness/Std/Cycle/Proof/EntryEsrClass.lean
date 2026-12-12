/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SvcCallEsr

/-! # Entry syndrome class from an entry receipt (burn-5, pipeline A40 tagged SvcCycleLift)

`entryEsr_class_of_receipt`: an exception taken from an EL0 AArch64 state (not T16) to `el ∈ {1, 2}`, whose
record reports a syndrome and whose type has the lower-level class `ec`, leaves `Boundary.entryEsr` with class
`ec` (the proof of modsys' `svc_call_esr`, for any record). Instances: `0x15` (SVC), `0x0D` (BTI). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem entryPState_EL'' (q : EntryQ) (el : BitVec 2) (p : ProcState) : (entryPState q el p).EL = el := by
  unfold entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi <;> rfl

theorem entryEsr_class_of_receipt {el : BitVec 2} {rec : ExceptionRecord} {pc : BitVec 64} {s t : State}
    (hRec : Iesb.Receipt Iesb.entrySub el rec pc 0 s t) (hLevels : el = 1#2 ∨ el = 2#2)
    (user : Debug.UserCtx s) (hT : s.regs.«__ThisInstrEnc» ≠ .__T16) {ec : Nat}
    (hk : ecLower rec.exceptype = some ec) (hne : (rec.exceptype == Exception.Exception_NV2DataAbort) = false)
    (hreports : reports rec = true) :
    t.regs.PSTATE.EL = el ∧ ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = (BitVec.ofInt 6 (ec : Int)).toNat := by
  obtain ⟨q, d, hq, -, -, hps, -, hesr, -⟩ := hRec
  have hEL : t.regs.PSTATE.EL = el := by
    rw [hps]
    exact entryPState_EL'' q el s.regs.PSTATE
  have hentry : Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Release.Boundary.entryEsr
    rcases hLevels with rfl | rfl <;> simp [hEL, esrOf]
  have hlt : s.regs.PSTATE.EL.toNat < el.toNat := by
    rw [user.el0]; rcases hLevels with rfl | rfl <;> decide
  have hU : Query (UsingAArch32 ()) s false := usingAArch32_false s user.aarch64 (by simp [user.aa64el0])
  have hcl := exceptionClassLowerV2 rec.exceptype ec el s hk hlt hU hT
  have hq11 := hq.2.2.2.2.2.2.2.2.2.2.1 hreports
  have hx : entryExc el rec q.nv2 = rec := by simp [entryExc, hne]
  rw [hx] at hq11
  obtain ⟨t1, e1, -⟩ := hq11
  obtain ⟨t2, e2, -⟩ := hcl
  rw [e1] at e2
  have hec : q.ec = (ec : Int) := by
    injection e2 with h1
    exact congrArg Prod.fst h1
  refine ⟨hEL, ?_⟩
  rw [hentry, hesr hreports, esrValue_class, hec]

end
end IsaWitness.Std.Cycle.Proof
