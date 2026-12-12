/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Model.SimdAccess.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}

theorem pstate_reachExec (H : S3Hyp inv s c acc) (hReach : ReachExec s sF sX drawn w) :
    sX.regs.PSTATE = s.regs.PSTATE := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have ps := (s4_chain inv s c acc H.toS3HypBase H.hnoReset s4 drawn hRF).2.2.2.1
  obtain ⟨_, _, hRegsF, hStepF, _⟩ := fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset H.noResidual
    H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have eq := userMid_stable setupStable_pstate sF .__A64 w hStepF hMid
  rw [hRegsF] at eq
  exact (eq.trans (setupStable_pstate.fetch s4 _)).trans ps

theorem laneSplitEntrySimd (H : S3Hyp inv s c acc) (hReach : ReachExec s sF sX drawn w) (see : Int) :
    hostAt (Register.SEE.set see sX.regs) = hostAt s.regs ∧
    el2At (Register.SEE.set see sX.regs) = el2At s.regs ∧
    el2TrapUsesFpen (Register.SEE.set see sX.regs) = el2TrapUsesFpen s.regs ∧
    el2TrapFpenDisabled (Register.SEE.set see sX.regs) = el2TrapFpenDisabled s.regs ∧
    (hasEL3 (Register.SEE.set see sX.regs) && el3TrapEnabled (Register.SEE.set see sX.regs)) = (hasEL3 s.regs && el3TrapEnabled s.regs) ∧
    streaming (Register.SEE.set see sX.regs) = streaming s.regs := by
  have ps := pstate_reachExec H hReach
  have fi := (reachExec_execInv H hReach).2.2.2
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨_, _, hRegsF, hStepF, _⟩ := fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset H.noResidual
    H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hRF _ sF hFetch
  have hb64 : ∀ k : Bank_BitVec_64, k ≠ .PMCCNTR_EL0 → k ≠ .PMOVSCLR_EL0 → k ≠ .PMOVSSET_EL0 →
      k ≠ .PMICNTR_EL0 → k ≠ .SPESampleEvents → sX.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
    intro k h1 h2 h3 h4 h5
    have e := userMid_stable (setupStable_b64 k h1 h2 h3 h4 h5) sF .__A64 w hStepF hMid
    rw [hRegsF] at e
    exact (e.trans ((setupStable_b64 k h1 h2 h3 h4 h5).fetch s4 _)).trans (reachFetch_b64 H.toS3HypBase hRF k)
  have e0 := hb64 .SCR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 := hb64 .HCR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 := hb64 .CPTR_EL2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := hb64 .CPTR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [hostAt, el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
    hostBits, el2TrapUsesFpen, el2TrapFpenDisabled, el3TrapEnabled, streaming, featureAt,
    Register.SEE, Regs.ref_Int, Register.SCR_EL3, Register.HCR_EL2, Register.CPTR_EL2,
    Register.CPTR_EL3, Regs.ref_BitVec_64, fi, ps, e0, e1, e2, e3, and_self]

end
end IsaWitness.Std.Cycle.Proof
