/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SystemTable
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Forms.System.Bundle
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Kit.FeatureProgram
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Forms.IntegerPac.RegisterPac
import all IsaWitness.Std.Forms.System.Core.Defs
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Std.Forms.System.PacHint.Defs
import all IsaWitness.Std.Forms.System.FeatureHints
import all IsaWitness.Std.Forms.System.FeatureHints.Defs
import all IsaWitness.Std.Forms.System.FixedHints
import all IsaWitness.Std.Forms.System.FixedHints.Defs
import all IsaWitness.Std.Forms.System.DebugChangeForms
import all IsaWitness.Std.Forms.System.DebugChangeForms.Defs
import all IsaWitness.Std.Forms.System.Dmb
import all IsaWitness.Std.Forms.System.Dmb.Defs
import all IsaWitness.Std.Forms.System.DsbForms
import all IsaWitness.Std.Forms.System.DsbForms.Defs
import all IsaWitness.Std.Forms.System.DsbBody.Defs
import all IsaWitness.Std.Forms.System.El0CallForms
import all IsaWitness.Std.Forms.System.El0CallForms.Defs
import all IsaWitness.Std.Forms.System.Isb
import all IsaWitness.Std.Forms.System.IsbBody.Defs
import all IsaWitness.Std.Forms.System.Sb
import all IsaWitness.Std.Forms.System.Sb.Defs
import all IsaWitness.Std.Forms.System.Udf
import all IsaWitness.Std.Forms.System.Udf.Defs
import all IsaWitness.Std.Forms.System.XpacHint

/-! # SystemCensus: 21 of the 25 system census candidates are `CensusFaultForm`

AUTIA/AUTIB hints, CLRBHB, DGH, PSB, TSB, NOP, YIELD, SEV, DCPS1-3, DMB, DSB, DSB nXS, HVC, SMC, ISB, SB,
UDF and the XPAC hint. The other four candidates (BRK, HLT, PACIA/PACIB hints) write `BTypeCompatible`
before a call that may fault, so `FaultOrder` does not hold for them as stated: `systemBTypeWrite`. -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace FaultOrder

theorem dsbBody (alias : DSBAlias) (domain : MBReqDomain) (nxs : Bool) (types : MBReqTypes) :
    FaultOrder (Forms.System.DsbBody.prog alias domain nxs types) := by
  unfold Forms.System.DsbBody.prog Forms.System.DsbBody.barrier
  cases alias <;> first
    | exact done
    | exact call (fun _ h => h) (fun _ => trivial) fun _ => done
    | exact closed.test (call (fun _ h => h) (fun _ => trivial) fun _ => done)
        (guarded (call (fun _ h => h) (fun _ => trivial) fun _ => done)
          (skip (call (fun _ h => h) (fun _ => trivial) fun _ => done)))

theorem pacHintProgram (keyA : Bool) (mode : Forms.System.PacHint.Mode) :
    FaultOrder (Forms.System.PacHint.program keyA mode) := by
  unfold Forms.System.PacHint.program Forms.System.PacHint.enabled
  exact closed.test (peek fun _ => peek fun _ => call (fun _ h => h) (fun _ => trivial) fun _ => write) done

theorem pacHintBody (keyA bti : Bool) (mode : Option Forms.System.PacHint.Mode) :
    FaultOrder (Forms.System.PacHint.body keyA bti mode) := by
  unfold Forms.System.PacHint.body
  split
  · exact fail
  · exact eod bti (pacHintProgram _ _)

theorem debugChange (target : BitVec 2) (bti : Bool) : FaultOrder (Forms.System.DebugChange.body target bti) := by
  unfold Forms.System.DebugChange.body Forms.System.DebugChange.finish Forms.System.DebugChange.undefinedExit
  exact closed.test (eod bti (call (fun _ h => h) (fun _ => trivial) fun _ => done)) (eod bti fail)

end FaultOrder

private theorem censusSysAutia : CensusFaultForm Forms.System.Autia.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.Autia.body Forms.System.Autia.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.Autia.body
  exact FaultOrder.pacHintBody _ _ _

private theorem censusSysAutib : CensusFaultForm Forms.System.Autib.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.Autib.body Forms.System.Autib.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.Autib.body
  exact FaultOrder.pacHintBody _ _ _

private theorem censusSysClrbhb : CensusFaultForm Forms.System.Clrbhb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases (Forms.System.FeatureHints.exec .FEAT_CLRBHB none) Forms.System.Clrbhb.form.seeIndex [4013] ?_⟩
  intro x
  dsimp only [Forms.System.FeatureHints.exec, Forms.System.FeatureHints.completion]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysDgh : CensusFaultForm Forms.System.Dgh.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases (Forms.System.FeatureHints.exec .FEAT_DGH none) Forms.System.Dgh.form.seeIndex [4015] ?_⟩
  intro x
  dsimp only [Forms.System.FeatureHints.exec, Forms.System.FeatureHints.completion]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysPsb : CensusFaultForm Forms.System.Psb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases (Forms.System.FeatureHints.exec .FEAT_SPE none) Forms.System.Psb.form.seeIndex [4020] ?_⟩
  intro x
  dsimp only [Forms.System.FeatureHints.exec, Forms.System.FeatureHints.completion]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysTsb : CensusFaultForm Forms.System.Tsb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases (Forms.System.FeatureHints.exec .FEAT_TRF none) Forms.System.Tsb.form.seeIndex [4023] ?_⟩
  intro x
  dsimp only [Forms.System.FeatureHints.exec, Forms.System.FeatureHints.completion]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysNop : CensusFaultForm Forms.System.Nop.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Nop.exec Forms.System.Nop.form.seeIndex [4019] ?_⟩
  intro x
  dsimp only [Forms.System.Nop.exec]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysYield : CensusFaultForm Forms.System.Yield.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Yield.exec Forms.System.Yield.form.seeIndex [4026] ?_⟩
  intro x
  dsimp only [Forms.System.Yield.exec]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysSev : CensusFaultForm Forms.System.Sev.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Sev.exec Forms.System.Sev.form.seeIndex [4021] ?_⟩
  intro x
  dsimp only [Forms.System.Sev.exec]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysDcps1 : CensusFaultForm Forms.System.Dcps1.fullWitness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.Dcps1.body Forms.System.Dcps1.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.Dcps1.body
  exact FaultOrder.debugChange _ _

private theorem censusSysDcps2 : CensusFaultForm Forms.System.Dcps2.fullWitness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.Dcps2.body Forms.System.Dcps2.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.Dcps2.body
  exact FaultOrder.debugChange _ _

private theorem censusSysDcps3 : CensusFaultForm Forms.System.Dcps3.fullWitness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.Dcps3.body Forms.System.Dcps3.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.Dcps3.body
  exact FaultOrder.debugChange _ _

private theorem censusSysDmb : CensusFaultForm Forms.System.Dmb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases (Forms.System.callBody Forms.System.Dmb.operation) Forms.System.Dmb.form.seeIndex [4096, 4097] ?_⟩
  intro x
  dsimp only [Forms.System.callBody]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysDsb : CensusFaultForm Forms.System.Dsb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Dsb.exec Forms.System.Dsb.form.seeIndex [4098, 4099, 4100] ?_⟩
  intro x
  dsimp only [Forms.System.Dsb.exec]
  exact FaultOrder.dsbBody _ _ _ _

private theorem censusSysDsbNxs : CensusFaultForm Forms.System.DsbNxs.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.DsbNxs.body Forms.System.DsbNxs.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.DsbNxs.body Forms.System.DsbNxs.undefinedExit
  exact FaultOrder.closed.test (FaultOrder.closed.bump (FaultOrder.eod b (FaultOrder.dsbBody _ _ _ _)))
    (FaultOrder.eod b FaultOrder.fail)

private theorem censusSysHvc : CensusFaultForm Forms.System.Hvc.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Hvc.exec Forms.System.Hvc.form.seeIndex [] ?_⟩
  intro x
  dsimp only [Forms.System.Hvc.exec, Forms.System.Hvc.prog]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysSmc : CensusFaultForm Forms.System.Smc.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Smc.exec Forms.System.Smc.form.seeIndex [] ?_⟩
  intro x
  dsimp only [Forms.System.Smc.exec, Forms.System.Smc.prog]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysIsb : CensusFaultForm Forms.System.Isb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Isb.exec Forms.System.Isb.form.seeIndex [] ?_⟩
  intro x
  dsimp only [Forms.System.Isb.exec, Forms.System.IsbBody.prog, Forms.System.IsbBody.spe]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysSb : CensusFaultForm Forms.System.Sb.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.Sb.exec Forms.System.Sb.form.seeIndex [] ?_⟩
  intro x
  dsimp only [Forms.System.Sb.exec, FeatureProgram.wrap, Forms.System.callBody]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

private theorem censusSysUdf : CensusFaultForm Forms.System.Udf.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.System.Udf.body Forms.System.Udf.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.System.Udf.body
  exact FaultOrder.eod b FaultOrder.fail

private theorem censusSysXpacHint : CensusFaultForm Forms.System.XpacHint.witness := by
  refine ⟨by decide +kernel, FaultOrder.cases Forms.System.XpacHint.exec Forms.System.XpacHint.form.seeIndex [] ?_⟩
  intro x
  dsimp only [Forms.System.XpacHint.exec, Forms.System.XpacHint.resultProg, Forms.IntegerPac.RegisterPac.output, LdstKit.setX]
  repeat' (first
    | exact FaultOrder.done
    | exact FaultOrder.fail
    | exact FaultOrder.write
    | (refine FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => ?_)
    | (refine FaultOrder.call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => ?_)
    | (refine FaultOrder.peek fun _ => ?_)
    | (refine FaultOrder.choice fun _ => ?_)
    | apply FaultOrder.skip
    | apply FaultOrder.closed.test
    | apply FaultOrder.closed.bump
    | apply FaultOrder.closed.bumps
    | apply FaultOrder.eod
    | split)

@[expose] noncomputable def formsSystemCensus : List Form :=
  [Forms.System.Autia.form,
   Forms.System.Autib.form,
   Forms.System.Clrbhb.form,
   Forms.System.Dgh.form,
   Forms.System.Psb.form,
   Forms.System.Tsb.form,
   Forms.System.Nop.form,
   Forms.System.Yield.form,
   Forms.System.Sev.form,
   Forms.System.Dcps1.form,
   Forms.System.Dcps2.form,
   Forms.System.Dcps3.form,
   Forms.System.Dmb.form,
   Forms.System.Dsb.form,
   Forms.System.DsbNxs.form,
   Forms.System.Hvc.form,
   Forms.System.Smc.form,
   Forms.System.Isb.form,
   Forms.System.Sb.form,
   Forms.System.Udf.form,
   Forms.System.XpacHint.form]

theorem checkedSystemCensus : CheckedCensus formsSystemCensus := by
  refine CheckedCensus.cons Forms.System.Autia.witness rfl censusSysAutia ?_
  refine CheckedCensus.cons Forms.System.Autib.witness rfl censusSysAutib ?_
  refine CheckedCensus.cons Forms.System.Clrbhb.witness rfl censusSysClrbhb ?_
  refine CheckedCensus.cons Forms.System.Dgh.witness rfl censusSysDgh ?_
  refine CheckedCensus.cons Forms.System.Psb.witness rfl censusSysPsb ?_
  refine CheckedCensus.cons Forms.System.Tsb.witness rfl censusSysTsb ?_
  refine CheckedCensus.cons Forms.System.Nop.witness rfl censusSysNop ?_
  refine CheckedCensus.cons Forms.System.Yield.witness rfl censusSysYield ?_
  refine CheckedCensus.cons Forms.System.Sev.witness rfl censusSysSev ?_
  refine CheckedCensus.cons Forms.System.Dcps1.fullWitness rfl censusSysDcps1 ?_
  refine CheckedCensus.cons Forms.System.Dcps2.fullWitness rfl censusSysDcps2 ?_
  refine CheckedCensus.cons Forms.System.Dcps3.fullWitness rfl censusSysDcps3 ?_
  refine CheckedCensus.cons Forms.System.Dmb.witness rfl censusSysDmb ?_
  refine CheckedCensus.cons Forms.System.Dsb.witness rfl censusSysDsb ?_
  refine CheckedCensus.cons Forms.System.DsbNxs.witness rfl censusSysDsbNxs ?_
  refine CheckedCensus.cons Forms.System.Hvc.witness rfl censusSysHvc ?_
  refine CheckedCensus.cons Forms.System.Smc.witness rfl censusSysSmc ?_
  refine CheckedCensus.cons Forms.System.Isb.witness rfl censusSysIsb ?_
  refine CheckedCensus.cons Forms.System.Sb.witness rfl censusSysSb ?_
  refine CheckedCensus.cons Forms.System.Udf.witness rfl censusSysUdf ?_
  refine CheckedCensus.cons Forms.System.XpacHint.witness rfl censusSysXpacHint ?_
  exact CheckedCensus.nil

/-- BRK, HLT and the PACIA/PACIB hints set `BTypeCompatible` (`markCompatible`, `prepareSP`) before a call,
so `ErrorOrder` (a non-SEE write must be followed by a call-free, raise-free tail) does not apply. -/
@[expose] def systemBTypeWrite : List Form :=
  [Forms.System.Brk.form, Forms.System.Hlt.form, Forms.System.PaciaHint.form, Forms.System.PacibHint.form]

theorem systemCensusCandidates_split : ∀ f ∈ systemCensusCandidates, f ∈ formsSystemCensus ∨ f ∈ systemBTypeWrite := by
  decide +kernel

theorem formsSystemCensus_length : formsSystemCensus.length = 21 := by decide +kernel

end
end IsaWitness.Std.Cycle.Proof
