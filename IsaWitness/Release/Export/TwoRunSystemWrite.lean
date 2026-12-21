/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Dit.Run
public import IsaWitness.Release.Export.TwoRunSystemAccess
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.ModelIface.Model
open IsaWitness.Forms.System.Missing11 IsaWitness.Release.Export.TwoRunSystemAccess
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemWrite
/-- Both BTI feature settings admit a ready, inactive register write. -/
theorem msr_witness (bt : Bool) : ∃ s : State, UserReady Msr.form s ∧
    featureAt s.regs .FEAT_BTI = bt ∧ btiFault s = false ∧
    (s.regs.TSTATE.depth >b 0) = false := by
  exact ⟨BtiStep.readyState bt, Forms.TwoRun.ReadyState.readyState_ready Msr.form
    (by decide) rfl bt, Forms.TwoRun.ReadyState.readyState_bti bt, rfl, rfl⟩

theorem write_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : BitVec 5) (_ : Int) (s : State), UserReady Msr.form s ∧ btiFault s = false ∧
      (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, _, hb, hd⟩ := msr_witness true
  exact ⟨R, inst, 7, 0, s, hu, hb, .inr hd⟩

/-- MSR DIT from any X register or XZR, including all PMU choice sites. -/
theorem msr_dit_step {real : Type} [SailReal real] (t : BitVec 5) (pc : Int) (s : State)
    (hu : UserReady Msr.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set Msr.form.seeIndex s.regs }
    let x := Forms.AddSubShift.rd64 t s.regs
    (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 5, t⟩) : SailM Unit) s =
      .ok () { skipState ([2897] ++ SysTable.pmuMaskSites s.regs ++ [2898, 2899]) v with
        regs := { v.regs with PSTATE := { v.regs.PSTATE with
          DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 24]) } } } := by
  let v := { s with regs := Register.SEE.set Msr.form.seeIndex s.regs }
  letI : Step.StepFacts := SveV1.stepSupplier
  refine Eq.trans (IsaWitness.Export.MissingSys.step_msr (real := real) 1 3 4 2 5 t pc s _
    hu rfl (Msr.extra_ok.encode_mask ⟨1,3,4,2,5,t⟩)) ?_
  have hc := sysAccess_idle v hi 3 3 4 2 5 t 0
  have hr := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Dit.Run.write t v
    ⟨hu.el0, hu.aarch64, hu.noAArch32Above, hu.securityEncoding, hu.aa64el0, hu.census.pmuCounters⟩
  change (let w := skipState ([2897] ++ SysTable.pmuMaskSites v.regs ++ [2898, 2899]) v
          let x := Forms.AddSubShift.rd64 t w.regs
          AArch64_SysRegWrite 3 3 4 2 5 t.toNat v =
            .ok () { w with regs := { w.regs with PSTATE := { w.regs.PSTATE with
              DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 24]) } } }) at hr
  dsimp only at hr
  rw [SysTable.Dit.skip_regs] at hr
  have hv : btiFault v = false := hb
  change (EodCases.eodW _ _).run v = _
  exact sysSeq_success v _ _ _ _ hv hc hr

/-- MSR NZCV from any X register or XZR, including all PMU choice sites. -/
theorem msr_nzcv_step {real : Type} [SailReal real] (t : BitVec 5) (pc : Int) (s : State)
    (hu : UserReady Msr.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set Msr.form.seeIndex s.regs }
    let x := Forms.AddSubShift.rd64 t s.regs
    let bits := Sail.BitVec.extractLsb x 31 28
    (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 0, t⟩) : SailM Unit) s =
      .ok () { skipState ([2897] ++ SysTable.pmuMaskSites s.regs ++ [2898, 2899]) v with
        regs := { v.regs with PSTATE := { v.regs.PSTATE with
          N := Sail.BitVec.extractLsb bits 3 3
          Z := Sail.BitVec.extractLsb bits 2 2
          C := Sail.BitVec.extractLsb bits 1 1
          V := Sail.BitVec.extractLsb bits 0 0 } } } := by
  let v := { s with regs := Register.SEE.set Msr.form.seeIndex s.regs }
  letI : Step.StepFacts := SveV1.stepSupplier
  refine Eq.trans (IsaWitness.Export.MissingSys.step_msr (real := real) 1 3 4 2 0 t pc s _
    hu rfl (Msr.extra_ok.encode_mask ⟨1,3,4,2,0,t⟩)) ?_
  have hc := sysAccess_idle v hi 3 3 4 2 0 t 0
  have hr := SysTable.Dit.nzcv t v
    ⟨hu.el0, hu.aarch64, hu.noAArch32Above, hu.securityEncoding, hu.aa64el0, hu.census.pmuCounters⟩
  simp only [SysTable.Dit.skip_regs] at hr
  have hv : btiFault v = false := hb
  change (EodCases.eodW _ _).run v = _
  exact sysSeq_success v _ _ _ _ hv hc hr

end IsaWitness.Release.Export.TwoRunSystemWrite
