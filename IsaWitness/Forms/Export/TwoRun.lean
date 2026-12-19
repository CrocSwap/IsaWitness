/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.AddSubImm
public import IsaWitness.Forms.TwoRun.PublicForm
public import IsaWitness.Forms.TwoRun.Plain
public import IsaWitness.Forms.TwoRun.Load
public import IsaWitness.Forms.TwoRun.BranchQuiet
public import IsaWitness.Forms.TwoRun.AddSubImmBr
public import IsaWitness.Forms.TwoRun.Ready
public import IsaWitness.Forms.TwoRun.BranchGcs
public import IsaWitness.Forms.TwoRun.AddSubImmG
public import IsaWitness.Forms.TwoRun.Witness
public import IsaWitness.Forms.TwoRun.BranchProfile
public import IsaWitness.Forms.TwoRun.LoadG
public import IsaWitness.Forms.TwoRun.SLoad
public import IsaWitness.Forms.TwoRun.SLdp
public import IsaWitness.Forms.TwoRun.SLoadExt
public import IsaWitness.Forms.TwoRun.SAluShift
public import IsaWitness.Forms.TwoRun.SAluImm
public import IsaWitness.Forms.TwoRun.SFlagsCond
public import IsaWitness.Forms.TwoRun.Store
public import IsaWitness.Forms.TwoRun.StoreIn

public import IsaWitness.Forms.TwoRun.SEorShift
public import IsaWitness.Forms.TwoRun.SExtract
public import IsaWitness.Forms.TwoRun.SMadd
public import IsaWitness.Forms.TwoRun.SSubs
public import IsaWitness.Forms.TwoRun.SVectorEor

/-!
# [X] `Forms.Export.TwoRun`: the Forms two-run rules (D1634)

The program-level two-run rules of the instruction classes and the decoder lift
(`Forms.TwoRun.decode_pair`), for Release to state against the Grades interface.
-/

public section
namespace IsaWitness.Forms.Export.InstructionFacts.TwoRun.LoadPair
export _root_.IsaWitness.Forms.TwoRun (sldpOffset_decode_pair_at)
end IsaWitness.Forms.Export.InstructionFacts.TwoRun.LoadPair

namespace IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluImm
export _root_.IsaWitness.Forms.TwoRun (sccmpImm_decode_pair)
end IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluImm
