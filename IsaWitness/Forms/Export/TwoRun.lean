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

/-!
# [X] `Forms.Export.TwoRun`: the Forms two-run rules (D1634)

The program-level two-run rules of the instruction classes and the decoder lift
(`Forms.TwoRun.decode_pair`), for Release to state against the Grades interface.
-/
