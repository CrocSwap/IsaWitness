/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-!
# S3: `CacheConfigRead` (the `CCSIDR` cache-geometry read)

`CacheConfigRead cache_sel` reads `CLIDR_EL1`, draws an undefined fallback value and returns a reset `CCSIDR`
entry or an `UNKNOWN` value; registers, memory and tags are unchanged. Its first statement asserts
`cache_sel[3:1] < 7`, so the lemma takes that as a premise.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 400000

public section

private theorem ps_unknownBits {W : Footprint} {sX : IsaWitness.Std.State} (n : Nat) :
    Ps W sX (__UNKNOWN_bits n) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem ps_undefBits {W : Footprint} {sX : IsaWitness.Std.State} (l : ChoiceLabel) (n : Nat) :
    Ps W sX (undefined_bitvector_at l n) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- `getCacheID` keeps the invariant for every level below 7 (the bound its asserts check). -/
theorem getCacheID_ps {W : Footprint} {sX : IsaWitness.Std.State} (level : Int) (data_cache : Bool)
    (h0 : 0 ≤ level) (h7 : level < 7) : Ps W sX (getCacheID level data_cache) := by
  have hb : ((0 ≤b level) && (level <b 7)) = true := by
    simp only [Bool.and_eq_true]; exact ⟨decide_eq_true h0, decide_eq_true h7⟩
  unfold getCacheID
  refine ps_bind (ps_readReg _) fun w0 => ?_
  refine ps_bind (ps_bind (ps_occLabel _) fun l => ps_undefBits l _) fun v => ?_
  split
  · exact ps_unknownBits _
  · split
    · exact ps_unknownBits _
    · exact ps_bind (ps_assert _ _ hb) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _
  · split
    · exact ps_unknownBits _
    · exact ps_bind (ps_assert _ _ hb) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _
  · split
    · exact ps_bind (ps_assert _ _ hb) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _
    · exact ps_bind (ps_assert _ _ hb) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _
  · exact ps_bind (ps_assert _ _ hb) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _
  · exact ps_pure _

/-- `CacheConfigRead` keeps the invariant when the selected level `cache_sel[3:1]` is below 7. -/
theorem cacheConfigRead_ps {W : Footprint} {sX : IsaWitness.Std.State} (cache_sel : BitVec 4)
    (hsel : (Sail.BitVec.extractLsb cache_sel 3 1).toNat < 7) : Ps W sX (CacheConfigRead cache_sel) := by
  unfold CacheConfigRead
  have h7 : ((Sail.BitVec.extractLsb cache_sel 3 1).toNat : Int) < 7 := by exact_mod_cast hsel
  refine ps_bind (ps_assert _ _ (decide_eq_true h7)) fun _ => ?_
  exact getCacheID_ps _ _ (Int.natCast_nonneg _) h7

/-- Call-site form for the system-register generator (`SysGen.okS.<model constant>`): leading `WriteFpOK W` and
`nRW = 0` hypotheses, then the model arguments, then the level bound. -/
theorem SysGen.okS.ArmFull.Functions.CacheConfigRead {W : Footprint} {sX : IsaWitness.Std.State}
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (cache_sel : BitVec 4)
    (hsel : (Sail.BitVec.extractLsb cache_sel 3 1).toNat < 7) : Ps W sX (CacheConfigRead cache_sel) :=
  cacheConfigRead_ps cache_sel hsel

/-- Satisfiability witness for the full hypothesis set of `cacheConfigRead_ps` together with the leading
`WriteFpOK W` / `nRW = 0` hypotheses of the call-site shape: the pilot state, `W = [SEE]`, `cache_sel = 0`. It covers
`SysGen.okS.ArmFull.Functions.CacheConfigRead`, whose hypotheses are exactly these. -/
theorem s3_cacheConfigRead_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State) (cache_sel : BitVec 4),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ (Sail.BitVec.extractLsb cache_sel 3 1).toNat < 7 ∧
      ExecInvW W sX sX ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (CacheConfigRead cache_sel sX) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  have hsel : (Sail.BitVec.extractLsb (0#4) 3 1).toNat < 7 := by decide
  exact ⟨_, _, 0#4, hW, ha64, hsel, hStart, ps_iff.1 (cacheConfigRead_ps _ hsel) _ hStart⟩

#print axioms getCacheID_ps
#print axioms cacheConfigRead_ps
#print axioms s3_cacheConfigRead_sat
#print axioms SysGen.okS.ArmFull.Functions.CacheConfigRead

end

end IsaWitness.Std.Cycle.Proof
