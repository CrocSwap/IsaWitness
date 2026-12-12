module
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- SME access errors use EC 29, outside the scalar system trap classes. -/
public theorem ps_smeSysTrap {W : Footprint} {sX : State} (hC : GapCtx W sX) (hW : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (target : BitVec 2)
    (hTarget : ∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    Ps W sX (AArch64_SystemAccessTrap target 29) := by
  refine ps_iff.2 ?_
  intro u hI
  have ht := hTarget u hI
  have hUpper : target ≠ EL0 := by rcases ht with rfl | ⟨rfl, _⟩ <;> decide
  have hAvail : haveEL u.regs target = true := by
    rcases ht with rfl | ⟨rfl, hOn⟩
    · rfl
    · exact el2Enabled_haveEL u hOn
  have h2 : target = 2#2 → (el2Enabled u).1 = true := by
    rcases ht with rfl | h
    · intro h; contradiction
    · exact fun _ => h.2
  have hel : target = 1#2 ∨ target = 2#2 ∨ target = 3#2 :=
    ht.imp_right (fun h => Or.inl h.1)
  have hW3 := writeFpOK3_of_gapFp hC.foot hW
  have hExec := (execInv_iff.1 (execInvW_iff.1 hI).1).1.1
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    sveSmeTrap_handoff target 29 u hExec.1.user.el0 hUpper hAvail (Or.inr rfl)
  have hKindL : EntryLivenessKindExt rec.exceptype := by
    rcases hKind with hk | hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  have hRepFar : Exception.reportsFar rec.exceptype = false := by
    rcases hKind with hk | hk <;> (rw [hk]; rfl)
  exact runOK2_of_take hW hW3 ha64 hI target hel rec _ 0 before same hAvail h2
    hKindL hNoPa hRepFar hRouted

end IsaWitness.Std.Cycle.Proof
