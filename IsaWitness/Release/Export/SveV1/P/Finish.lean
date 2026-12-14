/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Finish
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Forms.Impl.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem cntbReturns (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State) :
    Finish.Returns (Cntb.finish imm4 pattern rd) s := by
  haveI := stepSupplier
  exact Finish.cntb imm4 pattern rd s

theorem dupReturns (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State) :
    Finish.Returns (IsaWitness.Forms.Impl.Forms.Sve.Dup.finish d vl w rn) s := by
  haveI := stepSupplier
  exact Finish.dup d vl w rn s

theorem ptrueReturns (pd : Fin 16) (vl w : Nat) (pat : BitVec 5) (s : State) :
    Finish.Returns (IsaWitness.Forms.Impl.Forms.Sve.Ptrue.finish pd vl w pat) s := by
  haveI := stepSupplier
  exact Finish.ptrue pd vl w pat s

theorem whileloReturns (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State) :
    Finish.Returns (IsaWitness.Forms.Impl.Forms.Sve.Whilelo.finish pd vl w r rn rm) s := by
  haveI := stepSupplier
  exact Finish.whilelo pd vl w r rn rm s

end IsaWitness.Std.SveV1
