/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3GapReadArgsSat
public import IsaWitness.Std.Cycle.Proof.S3StraddleBlocked
public import IsaWitness.Std.Cycle.Proof.S3StraddleRead
import all IsaWitness.Chip.GB10.S3GapReadArgsSat
import all IsaWitness.Chip.GB10.S3AtomicCallSat
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3MemPremises

/-!
# Satisfiability of the VA bit-55 straddle facts on GB10's mapped witness (plan item 3.6)

At `Mapped.st false` (`witSt`, with the kernel's `E0PD1` from `KernelMaintainedCfg.e0pd1`), an 8-byte plain GPR
read at `0x007F_FFFF_FFFF_FFFC` straddles VA bit 55. Every hypothesis of `S3StraddleBlocked.straddle_faults` and of
`S3StraddleRead.memRead_lane0_runOK2` holds there, and so do their conclusions: the first byte's walk only faults,
and the read takes the data abort.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Chip.GB10.S3AtomicCallSat IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3GapReadArgsSat

namespace IsaWitness.Chip.GB10.S3StraddleSat
set_option autoImplicit false

public section

/-- The straddling address: bits 54..2 set, bit 55 clear. -/
abbrev vaS : BitVec 64 := 0x007FFFFFFFFFFFFC#64

theorem vaS_straddles : ¬ NoVaRangeStraddle vaS 8 := by unfold NoVaRangeStraddle; decide

theorem vaS_crosses : ¬ inQuantity16 vaS 8 := fun h => by
  have := inQuantity16_toNat h (by decide) (by decide)
  simp at this

set_option maxRecDepth 100000 in
private theorem witFp : WriteFpOK [] := by
  refine writeFpOK_of_strict fun el hel => ?_
  unfold Exception.Disj
  rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem witSt_nRW : witSt.regs.PSTATE.nRW = 0#1 := by
  have h := witSt_execInvW
  first | rfl | decide +kernel | exact h.1.1.1.1.user.aarch64

set_option maxRecDepth 100000 in
/-- **Non-vacuity of the straddle facts.** On GB10's mapped witness, an 8-byte plain read at `vaS` straddles bit 55,
is in scope under some configuration `c` with the kernel's `E0PD1`, its first byte's walk only faults
(`straddle_faults`), and the read call takes the data abort (`memRead_lane0_runOK2`). -/
theorem gb10_straddle_sat :
    ∃ (W : Footprint) (sX u : State) (acc : AccessDescriptor) (c : Translate.Cfg),
      ExecInvW W sX u ∧ ReadQ u 8 acc ∧ EL0E0pd1 u.regs ∧ Translate.InScope u vaS acc c ∧
      ¬ NoVaRangeStraddle vaS 8 ∧ ¬ inQuantity16 vaS 8 ∧
      (∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) vaS).alts,
        ∃ kind level, alt.outcome = .fault kind level) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read vaS 8 acc u) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hQ := gprQ8 false false
  have hk : EL0E0pd1 witSt.regs := hI.1.1.2.2.1.e0pd1
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ vaS
  have hF : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf (rdAcc false false .AccessType_GPR) aligned)
      vaS).alts, ∃ kind level, alt.outcome = .fault kind level :=
    fun m aligned => S3StraddleBlocked.straddle_faults hSc.cfg (by decide) vaS_straddles hk m _
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  have hNH : ((rdAcc false false .AccessType_GPR).acctype == .AccessType_ASIMD && 8 == 16 &&
      IsAligned__1 vaS 8) = false := rfl
  exact ⟨[], witSt, witSt, _, c, hI, gprQ8 false false, hk, hSc, vaS_straddles, vaS_crosses, hF,
    S3StraddleRead.memRead_lane0_runOK2 witFp witSt_nRW hI hSc hF hNH ⟨hTy, hWr, hRd, rfl, hAt, hRcw⟩
      (memPremises_of_execInvW hB hI hM) rfl (width_of_cross hW vaS_crosses) (misaligned_of_cross hW vaS_crosses)
      vaS_crosses⟩

/-- An upper-range straddling address: bits 55..2 set; the access carries out of bit 55. -/
abbrev vaU : BitVec 64 := 0x00FFFFFFFFFFFFFC#64

theorem vaU_straddles : ¬ NoVaRangeStraddle vaU 8 := by unfold NoVaRangeStraddle; decide

theorem vaU_crosses : ¬ inQuantity16 vaU 8 := fun h => by
  have := inQuantity16_toNat h (by decide) (by decide)
  simp at this

set_option maxRecDepth 100000 in
/-- **Non-vacuity, upper start.** The same at `vaU`, whose first byte is in the upper range: the fault comes from the
kernel's `E0PD1` (`e0pd_of_upper`), not from the input-range check. -/
theorem gb10_straddle_upper_sat :
    ∃ (W : Footprint) (sX u : State) (acc : AccessDescriptor) (c : Translate.Cfg),
      ExecInvW W sX u ∧ ReadQ u 8 acc ∧ EL0E0pd1 u.regs ∧ Translate.InScope u vaU acc c ∧ c.e0pd = true ∧
      ¬ NoVaRangeStraddle vaU 8 ∧
      (∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) vaU).alts,
        ∃ kind level, alt.outcome = .fault kind level) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read vaU 8 acc u) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hQ := gprQ8 false false
  have hk : EL0E0pd1 witSt.regs := hI.1.1.2.2.1.e0pd1
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ vaU
  have hF : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf (rdAcc false false .AccessType_GPR) aligned)
      vaU).alts, ∃ kind level, alt.outcome = .fault kind level :=
    fun m aligned => S3StraddleBlocked.straddle_faults hSc.cfg (by decide) vaU_straddles hk m _
  have hE := S3StraddleBridge.e0pd_of_upper hSc.cfg (by decide) hk
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
  have hNH : ((rdAcc false false .AccessType_GPR).acctype == .AccessType_ASIMD && 8 == 16 &&
      IsAligned__1 vaU 8) = false := rfl
  exact ⟨[], witSt, witSt, _, c, hI, gprQ8 false false, hk, hSc, hE, vaU_straddles, hF,
    S3StraddleRead.memRead_lane0_runOK2 witFp witSt_nRW hI hSc hF hNH ⟨hTy, hWr, hRd, rfl, hAt, hRcw⟩
      (memPremises_of_execInvW hB hI hM) rfl (width_of_cross hW vaU_crosses) (misaligned_of_cross hW vaU_crosses)
      vaU_crosses⟩

end

end IsaWitness.Chip.GB10.S3StraddleSat
