/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Proof of E2 v2 (data-abort hand-off). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

omit hMF in
/-- **E2 v2.1 (statement).** v2 plus the premise that the abort syndrome runs (v2 concluded it,
which is false
for a fault on which `AArch64_AbortSyndrome` fails an assertion). -/
def DataAbortEntryV21 : Prop :=
  ∀ (va : BitVec 64) (fault : FaultRecord) (s : State) (el2En s2 rme : Bool),
    fault.gpcf.gpf = .GPCF_None →
    (s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2) →
    RQ s (IsExternalAbort__1 fault) false → RQ s (HaveNV2Ext ()) false → RQ s (HaveRME ()) rme →
    RQ s (EL2Enabled ()) el2En → RQ s (IsSecondStage fault) s2 →
    (∀ t, Same s t → ∃ rec, Keeps (AArch64_AbortSyndrome .Exception_DataAbort fault va
        (abortTarget el2En ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) t rec) →
    Lead (AArch64_DataAbort va fault) s (fun Y => ∃ (rec : ExceptionRecord) (u : State),
      Same s u ∧ Keeps (AArch64_AbortSyndrome .Exception_DataAbort fault va
        (abortTarget el2En ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) u rec ∧
      Y = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget el2En ((Register.HCR_EL2.get s.regs).getLsbD 27) s2) rec
            s.regs._PC 0))

set_option hygiene false in
local macro "wsimp" : tactic =>
    `(tactic| (try simp (config := { decide := true }) only [ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, Bool.or_true,
  Bool.or_false, Bool.true_or, Bool.false_or, hEL, hcr_tge_beq, htg, hgpf, EL0, EL1, EL2, EL3,
      abortTarget,
  show (GPCF.GPCF_None == GPCF.GPCF_Fail) = false from rfl]))

set_option hygiene false in
local macro "kstep" : tactic => `(tactic| first
  | with_reducible exact keeps_pure _ _
  | with_reducible refine kr (by assumption) hE2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hS2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hRME fun _ _ => ?_
  | with_reducible refine kr (by assumption) hNV2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hEA fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_pstate s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_hcr s) fun _ _ => ?_)

theorem dataAbortEntryV21 : DataAbortEntryV21 := by
  intro va fault s el2 s2 rme hgpf hel hEA hNV2 hRME hE2 hS2 hAS
  generalize htg : (Register.HCR_EL2.get s.regs).getLsbD 27 = tge at hAS ⊢
  unfold AArch64_DataAbort
  refine lr_ex (same_refl' s) (draw_ex 871 _ (fun l t => ⟨_, rfl⟩) s) fun _ t1 e1 => ?_
  refine lr_ex e1 (draw_ex 872 _ (fun l t => ⟨_, rfl⟩) t1) fun _ t2 e2 => ?_
  refine lr e2 hEA fun t3 e3 => ?_
  simp only [Bool.false_eq_true, ite_false]
  refine lr_keep e3 (v := abortTarget el2 tge s2) ?_ fun t4 e4 => ?_
  · rcases hel with hEL | hEL
    all_goals
      cases el2
      · repeat (wsimp; kstep)
      · cases tge
        · cases s2 <;> repeat (wsimp; kstep)
        · repeat (wsimp; kstep)
  refine lr_keep e4 (thisInstrAddr_keeps t4) fun t5 e5 => ?_
  have hpc : t4.regs._PC = s.regs._PC := by rw [e4.1]
  rw [hpc]
  refine lr_ex e5 (draw_ex 873 _ (fun l t => ⟨_, rfl⟩) t5) fun _ t6 e6 => ?_
  refine lr (v := false) e6 (fun t et => kr et hEA fun u _ => by
    simp only [Bool.false_eq_true, ite_false]; exact keeps_pure _ _) fun t7 e7 => ?_
  refine lr_ex e7 (draw_ex 874 _ (fun l t => ⟨_, rfl⟩) t7) fun _ t8 e8 => ?_
  refine lr (v := false) e8 (fun t et => kr et hNV2 fun u _ => by
    simp only [Bool.false_and]; exact keeps_pure _ _) fun t9 e9 => ?_
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨rec, hrec⟩ := hAS t9 e9
  refine lr_keep e9 hrec fun t10 e10 => ?_
  exact lead_refl _ _ _ ⟨rec, t9, e9, hrec, rfl⟩

end IsaWitness.Std.Exception
