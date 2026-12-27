/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.PacCensus
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BTypeWriteProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.UserExceptionProjections
public import IsaWitness.Release.Export.Proof.Syndrome.SvcFlatRead
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Forms.Impl.Forms.System IsaWitness.Release.Export.FaultOrderProfile
open ProfileOrder

private theorem hint_output (d p n : BitVec 5) (sp : Bool)
    (op : BitVec 64 → BitVec 64 → PacOp) :
    ProfileOrder (IntegerPac.RegisterPac.output d p n sp op) :=
  peek fun _ => peek fun _ => call (fun _ h => h) fun _ => write fun _ => ⟨_, rfl⟩

private theorem auth_hint (key b : Bool) (m : Option PacHint.Mode) :
    ProfileOrder (PacHint.body key b m) := by
  cases m with
  | none => exact fail
  | some m =>
    exact eod b (test (peek fun _ => peek fun _ => call (fun _ h => h)
      fun _ => write fun _ => ⟨_, rfl⟩) done)

private theorem add_hint (op : BitVec 64 → BitVec 64 → PacOp) (b : Bool)
    (m : Option PacHint.Mode) : ProfileOrder (PacAddHint.program op b m) := by
  cases m with
  | none => exact fail
  | some m =>
    have tail : ProfileOrder (IsaWitness.Forms.Impl.EodCases.eodW b
        (PacAddHint.executeProg op m)) := eod b (test (hint_output _ _ _ _ _) done)
    dsimp only [PacAddHint.program, Option.elim]
    split
    · exact bump (test (skip (peek fun _ => Syndrome.errorQuiet_markCompatible tail))
        (peek fun _ => Syndrome.errorQuiet_markCompatible tail))
    · exact tail

private theorem isb_spe : ProfileOrder (IsbBody.spe .done) :=
  test (call (fun _ h => h) fun _ => done) done

def hintTable := [Autia.form, Autib.form, PaciaHint.form, PacibHint.form, XpacHint.form,
  Isb.form, Udf.form]

theorem checkedHints : CheckedProfile fullInventory hintTable := by
  refine
    profileCons Autia.data rfl ?_ <|
    profileCons Autib.data rfl ?_ <|
    profileCons PaciaHint.data rfl ?_ <|
    profileCons PacibHint.data rfl ?_ <|
    profileCons XpacHint.data rfl ?_ <|
    profileCons Isb.data rfl ?_ <|
    profileCons Udf.data rfl ?_ <|
    CheckedProfile.nil
  · exact ⟨by decide +kernel, by decide,
      eodCases Autia.body _ [] fun _ _ => auth_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases Autib.body _ [] fun _ _ => auth_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases PaciaHint.program _ [] fun _ _ => add_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      eodCases PacibHint.program _ [] fun _ _ => add_hint _ _ _⟩
  · exact ⟨by decide +kernel, by decide,
      IsaWitness.Release.Export.Profile.ProfileOrder.cases XpacHint.exec _ [] fun _ => test (hint_output _ _ _ _ _) done⟩
  · exact ⟨by decide +kernel, by decide,
      IsaWitness.Release.Export.Profile.ProfileOrder.cases Isb.exec _ [] fun _ => call (fun _ h => h) fun _ =>
        test (call (fun _ h => h) fun _ => isb_spe) isb_spe⟩
  · exact ⟨by decide +kernel, by decide, eodCases Udf.body _ [] fun b _ => eod b fail⟩

theorem hintKinds : ∀ f ∈ hintTable,
    ((fullInventory f).map fun w => w.effects.calls.all ((.pac :: memoryKinds).contains ·)) =
      some true := by decide +kernel

open IsaWitness.Release.Export.SysCensusRest

def systemPending := [Brk.form, .dcps1_aarch64_instrs_system_exceptions_debug_exception,
    .dcps2_aarch64_instrs_system_exceptions_debug_exception,
    .dcps3_aarch64_instrs_system_exceptions_debug_exception, Hlt.form, Dsb.form, DsbNxs.form] ++
  systemUserSys ++ systemSys ++ systemSupervisor ++ systemTimedWait

theorem systemSplit : ∀ g ∈ residualOther,
    g ∈ systemStatic ∨ g ∈ hintTable ∨ g ∈ systemPending := by decide +kernel

def reducedMemory :=
  formsStructureLane ++ IsaWitness.Release.Export.Memory.Lanes.formsStructureStores ++ formsWide

theorem reducedSplit : ∀ g ∈ remainingMemory,
    g ∈ pacTable ∨ g = Sve.Cntd.form ∨ g ∈ reducedMemory := by decide +kernel

def pending := systemPending ++ formsStructureLoads ++ reducedMemory ++ formsAtomic ++
  formsExclusive.drop 6 ++ formsExclPair ++ formsBranch

end IsaWitness.Release.Export.Faults
