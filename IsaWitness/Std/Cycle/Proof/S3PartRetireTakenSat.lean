/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartRetireTaken
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import Sail.AbstractRealRat

/-!
# Satisfiability of the `S3PartRetireTaken` hypotheses

On the ADD (immediate) pilot chain at its mapped reference state (`S3HypBase`, the real run to the pre-decode state
`ReachExec`), the fetched word classifies to the ADD witness, a covering case gives the direct branch of `ExecForm`
(`sExec = sX`), the word is not an LDXP overlap word, and the case program ends normally. This is every
state-level hypothesis of `execForm_runOK_of_gaps` and of the normal arm of `s3_partRetire_of_takenGaps`, at one
state. (The full `S3Hyp`, data backing included, is satisfied at the GB10 mapped state:
`Chip.GB10.CycleScopeSat.s3Hyp_sat_mapped`.)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000

public section

set_option maxHeartbeats 400000 in
/-- **Non-vacuous satisfiability** of the state-level hypotheses of `execForm_runOK_of_gaps` and of the normal arm
of `s3_partRetire_of_takenGaps`, on the ADD pilot chain. -/
theorem s3_partRetireTaken_sat (real : Type) [SailReal real] :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF sX : State)
      (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields)
      (sR : State),
      S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧ ExecForm real inv w sX sX d cs ∧
      LdxpOverlap128Word w = false ∧ (cs.prog real d.fields).run sX = .ok () sR := by
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, sFetch, sMidPre, sMidPost, _, _, d, c, hDraws, hPend, hPref, hAddr,
    hPcAddr, hFetch, hClass, hForm, hMid, hc, hctx, _, hrun, _⟩ :=
    pilot_addImm_topLevel_clean (real := real) wInv wInv_add witAddFields (witState witMemMapped) wHyp
  have hBtt1 : s1.regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by
    have hSame1 := takePending_false_same wHyp.ready.aarch64 (cycleDraws_state hDraws ▸ hPend)
    rw [hSame1.1]; exact wHyp.btt
  have hBttBeq : (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = false := by
    change (BEq.beq s1.regs.Branchtypetaken BranchType.BranchType_RESET) = false
    cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hBtt1
  have hreset := resetCheck_noop s1 hBttBeq
  rw [hPcAddr] at hAddr hFetch
  rcases d with ⟨f, W, hinvW, fields⟩
  simp only at hForm
  subst hForm
  have hW : W = Add.witness := Option.some.inj (hinvW.symm.trans wInv_add)
  subst hW
  have hfx : fields = witAddFields := Add.witness.spec.encode_inj (s7_classify_sound wInv _ _ hClass)
  subst hfx
  have hreach : ReachFetch (witState witMemMapped) sAddr drawn :=
    ⟨req, s0, s1, s1, sPref, hDraws, hPend, hreset, hPref, hAddr⟩
  have hexec : ReachExec (witState witMemMapped) sFetch sMidPre drawn (Add.encode witAddFields) :=
    ⟨sAddr, hreach, hFetch, hMid⟩
  have hl : LdxpOverlap128Word (Add.encode witAddFields) = false := by decide +kernel
  exact ⟨wInv, witState witMemMapped, witMappedCfg, witMappedAcc, sFetch, sMidPre, drawn, _,
    ⟨addImmForm, Add.witness, hinvW, witAddFields⟩, c, sMidPost, wS3HypBase, hexec,
    ⟨hc, hctx, Or.inl ⟨hClass, rfl⟩⟩, hl, hrun⟩

end


end IsaWitness.Std.Cycle.Proof
