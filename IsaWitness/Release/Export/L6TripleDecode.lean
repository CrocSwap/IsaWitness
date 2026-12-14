/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6TripleBody
public import IsaWitness.Release.Export.L6LaneTripleStartScope
public import IsaWitness.Release.Export.L6SimdStructL5AP5
import IsaWitness.Release.FormsStep.SimdStructureSingle
import IsaWitness.ModelIface.Step.Export.L6ZScope
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.L6.L5A IsaWitness.Cycle.Proof.L6.L5D
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Forms
open IsaWitness.Forms.Impl.Forms.SimdStructure
variable {x : State} {hi0 hi1 : BitVec 64}

theorem body (ready : ExecInv x x) (back : DataMemoryBacked x)
    (m : MemPremises x) (layout : Layout x) (base : (projRegs x).gpr 1 = 0xff0#64)
    (lo0 lo1 : BitVec 64) (old0 : (projRegs x).vlow 0 = hi0 +++ lo0)
    (old1 : (projRegs x).vlow 1 = hi1 +++ lo1) (en : Enabled x.regs) :
    Hit x Ld3Lane.form.seeIndex hi0 hi1 (Ld3Lane.program ld3SplitFields) := by
  change Hit _ _ _ _ (Impl.LdstKit.singleStructureNProg 3 true
    (.lane .double ⟨0,by decide⟩) 1#5 none 0)
  unfold Impl.LdstKit.singleStructureNProg Impl.LdstKit.structureBaseProg
  apply adv (show Enabled (entered x Ld3Lane.form.seeIndex).regs from
    ⟨en.host,en.el,en.uses,en.disabled,en.trap,en.stream⟩)
  apply draws
  apply descriptor ready back m layout base lo0 lo1 old0 old1
  exact fun a => ⟨_,rfl⟩

private abbrev onCase := Impl.BtiStep.caseOn Ld3Lane.exec Ld3Lane.form.seeIndex [7,4346]

theorem decoded (real : Type) [SailReal real] (ready : UserReady Ld3Lane.form x)
    (halt : Halted () x = .ok false x) (bt : featureAt x.regs .FEAT_BTI = true)
    (safe : btiFault x = false)
    (run : Hit x Ld3Lane.form.seeIndex hi0 hi1 (Ld3Lane.program ld3SplitFields)) :
    ∃ u t, (__DecodeExecute (real := real) .__A64 tripleWord : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) u ∧
      SyncEnd u t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (projRegs t).vlow 0 = hi0 +++ 0#64 ∧ (projRegs t).vlow 1 = hi1 +++ 0#64 := by
  have ctx : onCase.ctx.Holds x.regs := by
    intro a ha
    change a ∈ [Atom.feature .FEAT_BTI true] at ha
    rw [List.mem_singleton] at ha
    subst a
    simp [Atom.holds,bt]
  have hc : onCase ∈ Ld3Lane.data.cases := .tail _ (.head _)
  have step := IsaWitness.Release.FormsStep.SimdStructureSingle.step_Ld3Lane
  unfold FormData.Step at step
  rw [ite_eq_right (by decide : ¬ Ld3Lane.data.lawful = true)] at step
  have eq := step onCase hc real ld3SplitFields x.regs._PC.toNat x ready ctx
  let z := entered x Ld3Lane.form.seeIndex
  let y := bumpState 4346 (bumpState 7 z)
  obtain ⟨u,t,err,endOk⟩ := run y rfl rfl
  have de : (__DecodeA64 (real := real) x.regs._PC.toNat tripleWord : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) u := by
    apply eq.trans
    change (Prog.test btiFault _ (Ld3Lane.program ld3SplitFields)).run y = _
    rw [IsaWitness.Std.Prog.run_test, show btiFault y = false from safe, ite_eq_right (by decide)]
    exact err
  refine ⟨u,t,?_,endOk⟩
  rw [decodeExecute_eq tripleWord x halt ?_,de]
  intro e t he
  rw [de] at he
  cases he
  rfl

end IsaWitness.Release.L6.Triple
