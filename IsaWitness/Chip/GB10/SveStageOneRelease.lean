/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneNext
public import IsaWitness.Chip.GB10.SveStageOneIff
public import IsaWitness.Chip.GB10.SveStageOnePreempt
public import IsaWitness.Chip.GB10.SveStageOneBanks
public import IsaWitness.Chip.GB10.SveStageOneGpr
import all IsaWitness.Std.UserView.CycleBttAssemblyDefs
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

open IsaWitness.Std.UserView.Btt IsaWitness.Std.Exception.Iesb

/-- One final state for each of the fourteen sites. Retirement and exception
are disjoint and exhaustive. Retirement advances the PC and restricts the
writable banks. A missing observer word carries an interrupt receipt. -/
theorem gb10_sve_stage_one_release {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
    (cycleA64Word s = none →
    final.regs.PSTATE.EL ≠ EL0 ∧ BttNotReset final.regs ∧
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (off : Int) (cls : ExceptionClass),
      (cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧
      cls = ExceptionClass.ofException rec.exceptype ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      final.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s final ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get final.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) ∧
    (final.regs.PSTATE.EL = EL0 →
      final.regs._PC = s.regs._PC + 4#64 ∧
      (∀ i : Fin 31, i.val ≠ 6 → final.regs.gpr[i.val] = s.regs.gpr[i.val]) ∧
      (k ≠ cntbKey → final.regs.gpr = s.regs.gpr) ∧
      (k ≠ whileloKey → final.regs._P = s.regs._P) ∧
      (k ≠ ld1bBiKey → final.regs._Z = s.regs._Z)) ∧
    let retired := (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      ∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final)
    let exceptional :=
      (∃ req, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final) ∨
      (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
        (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
        ∃ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) t ∧
          ((IsExceptionTaken ex = true ∧ userEnd t = .ok () final) ∨
           (ex = .Error_Undefined () ∧ execHandler drawn.1 drawn.2 ex t =
             .error (.User (.Error_ExceptionTaken ())) final)))
    (final.regs.PSTATE.EL = EL0 ↔ retired) ∧
      (final.regs.PSTATE.EL ≠ EL0 ↔ exceptional) ∧ ¬ (retired ∧ exceptional) := by
  obtain ⟨final,ok,_⟩ := gb10_sve_stage_one_cycle (real := real) H matched aligned view h
  refine ⟨final, ok, gb10_sve_stage_one_preempt H matched aligned view ok, ?_,
    gb10_sve_stage_one_iff H matched aligned view h ok⟩
  intro user
  obtain ⟨others,allRegs⟩ := gb10_sve_stage_one_gpr H matched aligned view h ok user
  exact ⟨gb10_sve_stage_one_next H matched aligned view h ok user, others, allRegs,
    gb10_sve_stage_one_banks H matched aligned view h ok user⟩

end IsaWitness.Chip.GB10
end
