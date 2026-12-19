/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Arch.Interface.Exception.Iesb
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
import IsaWitness.ModelIface.Arch.Export.EntrySpsrBits
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Step.Export.SveV1.M
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.FarOccupancy

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Release IsaWitness.ModelIface
open IsaWitness.ModelIface.Arch.Export.EntrySpsrBits
namespace IsaWitness.Release.Export.AbortEntry
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A synchronous data abort taken from AArch64 EL0 reports the lower-level data
abort exception class in the selected ESR after the epilogue. -/
theorem dataAbort_ec {sub : SubFootprints} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {s z t : State}
    (levels : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (kind : rec.exceptype = .Exception_DataAbort)
    (el0 : s.regs.PSTATE.EL = 0#2) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa : featureAt s.regs .FEAT_AA64EL0 = true) (enc : s.regs.__ThisInstrEnc ≠ .__T16)
    (level : z.regs.PSTATE.EL = el) (receipt : Iesb.Receipt sub el rec ret off s z)
    (idle : Register.SPESampleInFlight.get z.regs = false) (done : userEnd z = .ok () t) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  letI : Step.StepFacts := SveV1.stepSupplier
  have feat : Arch.ArchFacts.Exception.Feat.Facts := inferInstance
  have ec : Arch.ArchFacts.Exception.Ec.Facts := inferInstance
  obtain ⟨q,_,reads,_,_,_,_,esr,_⟩ := receipt
  have lower : s.regs.PSTATE.EL.toNat < el.toNat := by
    rw [el0]; rcases levels with rfl | rfl | rfl <;> decide
  have mode := feat.usingAArch32_false s nrw (by simp [aa])
  have cls := ec.exceptionClassLowerV2 .Exception_DataAbort 36 el s rfl lower mode enc
  have rep : reports rec = true := by simp only [reports, kind]; rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,query,_⟩ := reads
  obtain ⟨_,ok,_⟩ := query rep
  have same : entryExc el rec q.nv2 = rec := by
    have ne : (Exception.Exception_DataAbort == Exception.Exception_NV2DataAbort) =
        false := by decide
    simp [entryExc, kind, ne]
  rw [same, kind] at ok
  obtain ⟨_,actual,_⟩ := cls
  rw [ok] at actual
  have code : q.ec = (36 : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  obtain ⟨lev,bank⟩ := SveV1.endBank idle done
  have selected : Boundary.entryEsr t = z.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [lev, level, bank]
    rcases levels with rfl | rfl | rfl <;> rfl
  rw [selected, esr rep, esrValue_class, code]
  decide

/-- Both fetch and data aborts preserve the two implemented controls in the saved
SPSR. Only PSTATE and feature equality are needed across pre-entry bookkeeping. -/
theorem ditSsbs {sub : SubFootprints} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {r : Regs} {s z t : State}
    (ps : s.regs.PSTATE = r.PSTATE) (fi : s.regs.FeatureImpl = r.FeatureImpl)
    (nrw : r.PSTATE.nRW = 0#1) (aa : featureAt r .FEAT_AA64EL0 = true)
    (dit : featureAt r .FEAT_DIT = true) (ssbs : featureAt r .FEAT_SSBS = true)
    (level : z.regs.PSTATE.EL = el) (receipt : Iesb.Receipt sub el rec ret off s z)
    (idle : Register.SPESampleInFlight.get z.regs = false) (done : userEnd z = .ok () t) :
    (t.regs.bank_BitVec_64 (spsrOf t.regs.PSTATE.EL)).extractLsb' 24 1 = r.PSTATE.DIT ∧
    (t.regs.bank_BitVec_64 (spsrOf t.regs.PSTATE.EL)).extractLsb' 12 1 = r.PSTATE.SSBS := by
  letI : Step.StepFacts := SveV1.stepSupplier
  have feat : ∀ f, featureAt s.regs f = featureAt r f := by
    intro f
    unfold featureAt
    rw [fi]
  obtain ⟨q,d,reads,_,saved,_⟩ := receipt
  obtain ⟨lev,bank⟩ := SveV1.endBank idle done
  have rw0 : s.regs.PSTATE.nRW = 0#1 := by rw [ps, nrw]
  have a64 := (feat _).trans aa
  rw [bank, lev, level, saved]
  constructor
  · rw [entrySpsr_bit q rec d 24 (by decide) (by decide) (by decide),
      psr_dit s rw0 a64 q.psr reads.1, feat, dit, ps, ite_eq_left rfl]
  · rw [entrySpsr_bit q rec d 12 (by decide) (by decide) (by decide),
      psr_ssbs s rw0 a64 q.psr reads.1, feat, ssbs, ps, ite_eq_left rfl]

open IsaWitness.Release.Instruction.Atomic.Synthetic (st)

theorem dataAbort_ec_sat :
    ∃ (sub : SubFootprints) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
      (off : Int) (s z t : State),
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧ rec.exceptype = .Exception_DataAbort ∧
      s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧ s.regs.__ThisInstrEnc ≠ .__T16 ∧
      z.regs.PSTATE.EL = el ∧ Iesb.Receipt sub el rec ret off s z ∧
      Register.SPESampleInFlight.get z.regs = false ∧ userEnd z = .ok () t := by
  obtain ⟨s,z,t,el,rec,regs,levels,kind,level,receipt,idle,done⟩ :=
    FarOccupancy.dataAbortReceipt
  refine ⟨Iesb.entrySub,el,rec,st.regs._PC,0,s,z,t,levels.imp_right Or.inl,kind,
    ?_,?_,?_,?_,level,receipt,idle,done⟩
  · rw [regs]; rfl
  · rw [regs]; rfl
  · rw [regs]; decide +kernel
  · rw [regs]; change __InstrEnc.__A64 ≠ .__T16; intro h; cases h

theorem ditSsbs_sat :
    ∃ (sub : SubFootprints) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
      (off : Int) (r : Regs) (s z t : State),
      s.regs.PSTATE = r.PSTATE ∧ s.regs.FeatureImpl = r.FeatureImpl ∧ r.PSTATE.nRW = 0#1 ∧
      featureAt r .FEAT_AA64EL0 = true ∧ featureAt r .FEAT_DIT = true ∧
      featureAt r .FEAT_SSBS = true ∧ z.regs.PSTATE.EL = el ∧
      Iesb.Receipt sub el rec ret off s z ∧
      Register.SPESampleInFlight.get z.regs = false ∧ userEnd z = .ok () t := by
  obtain ⟨s,z,t,el,rec,regs,_,_,level,receipt,idle,done⟩ :=
    FarOccupancy.dataAbortReceipt
  refine ⟨Iesb.entrySub,el,rec,st.regs._PC,0,st.regs,s,z,t,
    congrArg Regs.PSTATE regs,congrArg Regs.FeatureImpl regs,rfl,?_,?_,?_,level,receipt,idle,done⟩
  all_goals decide +kernel

end IsaWitness.Release.Export.AbortEntry
