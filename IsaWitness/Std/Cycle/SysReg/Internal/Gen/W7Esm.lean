module
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
private theorem cptr3_not_gapFp {ws : List Loc} {cs : List CallKind} (hws : ∀ l ∈ ws, l ∈ Cycle.takenLocs) :
    Loc.bBitVec_64 .CPTR_EL3 ∉ execWritesFp (ws ++ callWrites cs) := fun hb => by
  have h := mem_gapFp hws hb
  revert h
  decide +kernel

/-- `CPTR_EL3` at the pre-decode state is its cycle-start value. -/
private theorem cptr3_reachExec {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    sX.regs.bank_BitVec_64 .CPTR_EL3 = s.regs.bank_BitVec_64 .CPTR_EL3 := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  have hP4 := reachFetch_b64 H hRF .CPTR_EL3
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have st := setupStable_b64 .CPTR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [userMid_stable st sF .__A64 w hStepF hMid, hRegsF]
  exact (st.fetch _ _).trans hP4

/-- D172 disables the final SVCR access gate, including after any writes
within the current form's footprint. -/
public theorem esm_off_of_gap {W : Footprint} {sX u : State} (hC : GapCtx W sX)
    (hI : ExecInvW W sX u) : _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get u.regs) = 0#1 := by
  obtain ⟨_, s, _, _, _, _, _, H, hReach⟩ := hC.reach
  obtain ⟨ws, cs, rfl, hws⟩ := hC.foot
  have hu := execInvW_b64 hI .CPTR_EL3 (cptr3_not_gapFp hws)
  have hX := cptr3_reachExec H.toS3HypBase hReach
  have h0 := H.el3SysTrapRes0.1 H.syncCfg.1.2.2.2.1
  show _get_CPTR_EL3_Type_ESM (u.regs.bank_BitVec_64 .CPTR_EL3) = 0#1
  rw [hu, hX]
  exact h0

end IsaWitness.Std.Cycle.Proof
