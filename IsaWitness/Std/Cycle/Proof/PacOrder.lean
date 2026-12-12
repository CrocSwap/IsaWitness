/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Forms.IntegerPac.Autda
public import IsaWitness.Std.Forms.IntegerPac.Autdb
public import IsaWitness.Std.Forms.IntegerPac.Autia
public import IsaWitness.Std.Forms.IntegerPac.Autib
public import IsaWitness.Std.Forms.IntegerPac.Pacda
public import IsaWitness.Std.Forms.IntegerPac.Pacdb
public import IsaWitness.Std.Forms.IntegerPac.Pacia
public import IsaWitness.Std.Forms.IntegerPac.Pacib
public import IsaWitness.Std.Forms.IntegerPac.Pacga
public import IsaWitness.Std.Forms.IntegerPac.Xpac
public import IsaWitness.Std.Forms.Sve.Cntd
import all IsaWitness.Std.Forms.IntegerPac.Autda
import all IsaWitness.Std.Forms.IntegerPac.Autdb
import all IsaWitness.Std.Forms.IntegerPac.Autia
import all IsaWitness.Std.Forms.IntegerPac.Autib
import all IsaWitness.Std.Forms.IntegerPac.Pacda
import all IsaWitness.Std.Forms.IntegerPac.Pacdb
import all IsaWitness.Std.Forms.IntegerPac.Pacia
import all IsaWitness.Std.Forms.IntegerPac.Pacib
import all IsaWitness.Std.Forms.IntegerPac.Pacga
import all IsaWitness.Std.Forms.IntegerPac.Xpac
import all IsaWitness.Std.Forms.IntegerPac.RegisterPac
import all IsaWitness.Std.Forms.Sve.Cntd
import all IsaWitness.Std.Forms.Sve.Cntd.Defs
import all IsaWitness.Std.Forms.Sve.CountResult.Defs
import all IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Kit.SveAccess.Trap.Defs
import all IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Base.Schema.Defs

/-! # PacOrder: the 10 integer PAC forms and SVE `CNTD` are `CensusFaultForm`

PAC (`AUTDA`/`AUTDB`/`AUTIA`/`AUTIB`/`PACDA`/`PACDB`/`PACIA`/`PACIB`/`PACGA`/`XPAC`): the permission or
feature test, then two register reads, the PAC call (never a taken exception) and one register write.
`CNTD`: the feature test, `checkSVE` (its traps pass the current PC and offset zero), then the length
queries and one register write. -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem pacOutput (d p n : BitVec 5) (sp : Bool) (op : BitVec 64 → BitVec 64 → PacOp) :
    FaultOrder (Forms.IntegerPac.RegisterPac.output d p n sp op) := by
  unfold Forms.IntegerPac.RegisterPac.output LdstKit.setX
  exact peek fun _ => peek fun _ => call (fun _ h => h) (fun _ => trivial) fun _ => write

theorem pacProgram (bti : Bool) (z : BitVec 1) (d n : BitVec 5) (op : BitVec 64 → BitVec 64 → PacOp) :
    FaultOrder (Forms.IntegerPac.RegisterPac.program bti z d n op) := by
  unfold Forms.IntegerPac.RegisterPac.program Forms.IntegerPac.RegisterPac.undef
  exact closed.test (eod bti (pacOutput _ _ _ _ _)) (eod bti fail)

theorem sveEnter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    FaultOrder (SveAccess.enterTrap kind code target) := by
  unfold SveAccess.enterTrap
  exact choice fun _ => choice fun _ => choice fun _ =>
    call (fun _ h => h) (fun _ => And.intro rfl rfl) fun _ => done

theorem fpTrap (target : BitVec 2) : FaultOrder (SimdAccess.fpTrap target) := by
  unfold SimdAccess.fpTrap
  exact call (fun _ h => h) (fun _ => trivial) fun _ => done

theorem checkSVE {next : Prog} (h : FaultOrder next) : FaultOrder (SveAccess.checkSVE next) :=
  SveAccess.checkSVE_closed closed sveEnter fpTrap fail h

theorem cntdFinish (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    FaultOrder (SveCount.finish imm4 pattern rd) := by
  have last : FaultOrder (GprResult.prog [1743] rd (SveCount.countValue imm4 pattern)) := by
    unfold GprResult.prog
    exact closed.bumps _ write
  unfold SveCount.finish
  exact closed.test (SimdControlFacts.lengthSetup closed true last)
    (SimdControlFacts.lengthSetup closed false last)

end FaultOrder

private theorem censusPac0 : CensusFaultForm Forms.IntegerPac.Autda.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Autda.program Forms.IntegerPac.Autda.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Autda.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac1 : CensusFaultForm Forms.IntegerPac.Autdb.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Autdb.program Forms.IntegerPac.Autdb.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Autdb.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac2 : CensusFaultForm Forms.IntegerPac.Autia.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Autia.program Forms.IntegerPac.Autia.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Autia.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac3 : CensusFaultForm Forms.IntegerPac.Autib.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Autib.program Forms.IntegerPac.Autib.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Autib.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac4 : CensusFaultForm Forms.IntegerPac.Pacda.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Pacda.program Forms.IntegerPac.Pacda.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Pacda.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac5 : CensusFaultForm Forms.IntegerPac.Pacdb.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Pacdb.program Forms.IntegerPac.Pacdb.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Pacdb.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac6 : CensusFaultForm Forms.IntegerPac.Pacia.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Pacia.program Forms.IntegerPac.Pacia.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Pacia.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac7 : CensusFaultForm Forms.IntegerPac.Pacib.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Pacib.program Forms.IntegerPac.Pacib.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Pacib.program
  exact FaultOrder.pacProgram _ _ _ _ _

private theorem censusPac8 : CensusFaultForm Forms.IntegerPac.Pacga.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Pacga.program Forms.IntegerPac.Pacga.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Pacga.program Forms.IntegerPac.Pacga.outputProg Forms.IntegerPac.RegisterPac.undef
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.pacOutput _ _ _ _ _)) (FaultOrder.eod b FaultOrder.fail)

private theorem censusPac9 : CensusFaultForm Forms.IntegerPac.Xpac.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.IntegerPac.Xpac.program Forms.IntegerPac.Xpac.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.IntegerPac.Xpac.program Forms.IntegerPac.Xpac.outputProg Forms.IntegerPac.RegisterPac.undef
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.pacOutput _ _ _ _ _)) (FaultOrder.eod b FaultOrder.fail)

private theorem censusCntd : CensusFaultForm Forms.Sve.Cntd.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Forms.Sve.Cntd.body Forms.Sve.Cntd.form.seeIndex [] ?_⟩
  intro b x
  unfold Forms.Sve.Cntd.body Forms.Sve.Cntd.undef SimdAccess.testRegs
  exact FaultOrder.closed.test (FaultOrder.eod b (FaultOrder.checkSVE (FaultOrder.cntdFinish _ _ _)))
    (FaultOrder.eod b FaultOrder.fail)

@[expose] noncomputable def formsPacOrder : List Form :=
  [Forms.IntegerPac.Autda.form,
   Forms.IntegerPac.Autdb.form,
   Forms.IntegerPac.Autia.form,
   Forms.IntegerPac.Autib.form,
   Forms.IntegerPac.Pacda.form,
   Forms.IntegerPac.Pacdb.form,
   Forms.IntegerPac.Pacia.form,
   Forms.IntegerPac.Pacib.form,
   Forms.IntegerPac.Pacga.form,
   Forms.IntegerPac.Xpac.form,
   Forms.Sve.Cntd.form]

theorem checkedPacOrder : CheckedCensus formsPacOrder := by
  refine CheckedCensus.cons Forms.IntegerPac.Autda.witness rfl censusPac0 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Autdb.witness rfl censusPac1 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Autia.witness rfl censusPac2 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Autib.witness rfl censusPac3 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Pacda.witness rfl censusPac4 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Pacdb.witness rfl censusPac5 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Pacia.witness rfl censusPac6 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Pacib.witness rfl censusPac7 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Pacga.witness rfl censusPac8 ?_
  refine CheckedCensus.cons Forms.IntegerPac.Xpac.witness rfl censusPac9 ?_
  refine CheckedCensus.cons Forms.Sve.Cntd.witness rfl censusCntd ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
