/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.AccessPath
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Release.Export.SveV1.P.Finish
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Step.Export.S3DataAbort

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem gb10_noSME {r : Regs} (matched : MatchesChipFull gb10 r) :
    featureAt r .FEAT_SME = false := by
  obtain ⟨i, coreMatch, _⟩ := matched
  apply coreMatch.2.2
  change (core i).implemented .FEAT_SME = some false
  unfold core
  split <;> rfl

theorem accessPath (p : Prog) (s : State) (matched : MatchesChipFull gb10 s.regs) :
    AccessPath s p ((checkSVE p).run s) :=
  sve_prog_access_path p s (gb10_noSME matched)

theorem gb10_sve {r : Regs} (matched : MatchesChipFull gb10 r) :
    featureAt r .FEAT_SVE = true := by
  obtain ⟨i, coreMatch, _⟩ := matched
  apply coreMatch.2.2
  change (core i).implemented .FEAT_SVE = some true
  unfold core
  split <;> rfl


open IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms.Sve

theorem cntbPath (x : Cntb.Fields) (b : Bool) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    BodyPath s ((Cntb.body b x).run s) := by
  haveI := stepSupplier
  exact gatePath s s rfl (Cntb.finish x.imm4 x.pattern x.rd) b phase
    (gb10_sve matched) (gb10_noSME matched) (cntbReturns _ _ _)

theorem dupPath (x : Dup.Fields) (b : Bool) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    BodyPath s ((IsaWitness.Forms.Impl.Forms.Sve.Dup.body b x).run s) := by
  haveI := stepSupplier
  exact lengthPath (fun vl => Dup.finish (Dup.destination x) vl
    (Dup.width x) x.rn) b s phase (gb10_sve matched)
    (gb10_noSME matched) (fun _ => dupReturns _ _ _ _)

theorem ptruePath (x : Ptrue.Fields) (b : Bool) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    BodyPath s ((IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body b x).run s) := by
  haveI := stepSupplier
  exact lengthPath (fun vl => Ptrue.finish (Ptrue.destination x) vl
    (Ptrue.width x) x.pattern) b s phase (gb10_sve matched)
    (gb10_noSME matched) (fun _ => ptrueReturns _ _ _ _)

theorem whileloPath (x : Whilelo.Fields) (b : Bool) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    BodyPath s ((IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body b x).run s) := by
  haveI := stepSupplier
  exact lengthPath (fun vl => Whilelo.finish (Whilelo.destination x) vl
    (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm) b s phase (gb10_sve matched)
    (gb10_noSME matched) (fun _ => whileloReturns _ _ _ _ _ _)

end IsaWitness.Std.SveV1
