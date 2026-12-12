/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Arch.Exception.Internal.Head5
public import IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryBranchRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Irq
public import IsaWitness.Std.Model.Regime
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

private theorem sve_vector_branch (el : BitVec 2) (s : State)
    (hel : s.regs.PSTATE.EL = el)
    (hne : el ≠ EL0) (haveLevel : haveEL s.regs el = true) (no32 : noAArch32Above s.regs)
    (hRW : s.regs.PSTATE.nRW = 0#1) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ t, AArch64_BranchAddr 0x400#64 el s = .ok 0x400#64 t := by
  have hU := usingAArch32_run s hRW h64
  obtain ⟨n, u, hTop, hu, hn⟩ := addrTop_entry_ok 0x400#64 el s hne haveLevel no32
  obtain h | h := hn
  · rw [h] at hTop
    obtain ⟨host, v, hv, hvRegs⟩ := elIsInHost_ok el u (hu ▸ no32)
    have cur : (Register.PSTATE.get u.regs).EL = el := hu ▸ hel
    have hHost : IsInHost () u = .ok host v := by
      simp only [IsInHost, bind, EStateM.bind, PreSail.readReg_apply, cur, hv]
    by_cases same : el = EL1
    · rw [same] at hTop
      refine ⟨u,?_⟩
      simp [AArch64_BranchAddr, bind, EStateM.bind, pure_apply, ArmFull.assert, PreSail.assert,
        hU, hTop, same] <;> rfl
    · refine ⟨v,?_⟩
      simp [AArch64_BranchAddr, bind, EStateM.bind, pure_apply, ArmFull.assert, PreSail.assert,
        hU, hTop, hne, same, hHost] <;> cases host <;> rfl
  · rw [h] at hTop
    exact ⟨u, by simp [AArch64_BranchAddr, bind, EStateM.bind, pure_apply, ArmFull.assert,
      PreSail.assert, hU, hTop]⟩

public theorem sve_entry_vector_pc {el : BitVec 2} {s : State} {q : EntryQ} {rec : ExceptionRecord}
    (levels : el = EL1 ∨ el = EL2) (reads : q.Reads el rec 0 s)
    (el0 : s.regs.PSTATE.EL = EL0)
    (v1 : Register.VBAR_EL1.get s.regs = 0#64) (v2 : Register.VBAR_EL2.get s.regs = 0#64)
    (no32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h32 : featureAt s.regs .FEAT_AA32EL0 = false)
    (level : haveEL s.regs el = true) : q.pc = 0x400#64 := by
  have ne : el ≠ EL0 := by rcases levels with rfl | rfl <;> decide
  have lt : s.regs.PSTATE.EL.toNat < el.toNat := by
    rw [el0]
    rcases levels with rfl | rfl <;> decide
  obtain ⟨_,_,_,_,_,_,_,_,vb,_,_,branch,_,lower,_⟩ := reads
  obtain ⟨_,lo,_⟩ := lower lt
  obtain ⟨_,low⟩ := lowerUsing32_ok el s ne el0 h32 no32 h64
  have flag := (EStateM.Result.ok.inj (lo.symm.trans low)).1
  have base : q.vbar = 0#64 := by
    obtain ⟨t,ok,regs,_⟩ := vb
    unfold VBAR_read at ok
    obtain ⟨_,u,_,h⟩ := IsaWitness.Std.Exception.bind_ok ok
    rcases levels with rfl | rfl
    · change (readReg Register.VBAR_EL1 : SailM (BitVec 64)) u = _ at h
      have val : (readReg Register.VBAR_EL1 : SailM (BitVec 64)) u = .ok (Register.VBAR_EL1.get u.regs) u := rfl
      rw [val] at h
      exact (EStateM.Result.ok.inj h).1.symm.trans (by rw [(EStateM.Result.ok.inj h).2,regs,v1])
    · change (readReg Register.VBAR_EL2 : SailM (BitVec 64)) u = _ at h
      have val : (readReg Register.VBAR_EL2 : SailM (BitVec 64)) u = .ok (Register.VBAR_EL2.get u.regs) u := rfl
      rw [val] at h
      exact (EStateM.Result.ok.inj h).1.symm.trans (by rw [(EStateM.Result.ok.inj h).2,regs,v2])
  have addr : vectorAddr q el s.regs.PSTATE 0 = 0x400#64 := by
    rw [vectorAddr,vectorOffset,base,ite_eq_left lt,flag]
    rfl
  obtain ⟨_,br,_⟩ := branch
  rw [addr] at br
  obtain ⟨_,exactPc⟩ := sve_vector_branch el (entryView el s) rfl ne level no32 rfl h64
  exact (EStateM.Result.ok.inj (br.symm.trans exactPc)).1

end IsaWitness.Chip.GB10
