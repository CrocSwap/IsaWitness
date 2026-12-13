/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.UndefEntry
import IsaWitness.ModelIface.Arch.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! L1 #6 (P3): the UNDEFINED-instruction hand-off. From EL0, `AArch64_UndefinedFault` reaches
`AArch64_TakeException` at EL2 when EL2 is enabled and `HCR_EL2.TGE` is set, else at EL1, with an
uncategorized
record and the current PC as return address. The EL2 target arises only under `EL2Enabled` (census
row 591). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false

theorem undefTarget_eq (el2En tge : Bool) : undefTarget el2En tge = if el2En && tge then EL2 else
    EL1 := by
  unfold undefTarget; rfl

theorem undefTarget_el2 (el2En tge : Bool) (h : undefTarget el2En tge = EL2) : el2En = true := by
  cases el2En <;> cases tge <;> simp_all [undefTarget_eq, EL1, EL2]

/-- From EL0, `AArch64_UndefinedFault` hands off to `AArch64_TakeException` at `undefTarget`. -/
theorem undefEntry (s : State) (el2En tge : Bool) (h0 : s.regs.PSTATE.EL = EL0)
    (hE2 : ∀ t, Same s t → Keeps (EL2Enabled ()) t el2En) (hT : (Register.HCR_EL2.get
        s.regs).getLsbD 27 = tge) :
    Lead (AArch64_UndefinedFault ()) s (fun Y => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_Uncategorized ∧ rec.syndrome = 0 ∧
      Y = AArch64_TakeException (undefTarget el2En tge) rec s.regs._PC 0) := by
  obtain ⟨u, hu, g1, g2, g3, g4⟩ := hE2 s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨r0, hr0, hty, hsy⟩ := excSyndrome_keeps .Exception_Uncategorized u
  obtain ⟨u2, hu2, k1, k2, k3, k4⟩ := hr0
  refine ⟨_, u2, ⟨r0, hty, hsy, rfl⟩, ⟨k1.trans g1, k2.trans g2, k3.trans g3, k4.trans g4⟩, ?_⟩
  unfold AArch64_UndefinedFault
  have hpc := IsaWitness.Std.thisInstrAddr_run u
  have rP : ∀ t : State, (PreSail.readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t
      := fun _ => rfl
  have rH : ∀ t : State, (PreSail.readReg Register.HCR_EL2 : SailM (BitVec 64)) t =
      .ok (Register.HCR_EL2.get t.regs) t := fun _ => rfl
  have hel : u2.regs.PSTATE.EL = EL0 := by rw [k1, g1]; exact h0
  have hcr : (Register.HCR_EL2.get u.regs).getLsbD 27 = tge := by rw [g1]; exact hT
  simp only [bind, EStateM.bind, rP, pure, EStateM.pure, h0, beq_self_eq_true, ite_true]
  rw [g1] at hpc
  cases el2En <;>
  · simp only [hu, EStateM.bind, EStateM.pure, rH, hcr_tge_beq, hcr, ite_true, ite_false,
      Bool.false_eq_true,
      hpc, hu2, hel]
    cases tge <;> simp [EL0, EL1, undefTarget_eq]

end IsaWitness.Std.Exception
