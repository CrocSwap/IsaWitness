/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.PhaseZero
public import IsaWitness.Release.Export.SveV1.R
public import IsaWitness.Forms.Export.SveV1.P.Cntb
import IsaWitness.ModelIface.Decode.Export.SveV1.P.Cntb
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveCntb
open IsaWitness.ModelIface.Decode.SveV1
open IsaWitness.ModelIface.Decode.SimdRouting (fld)
open IsaWitness.Forms.Impl.Forms.Sve.Cntb
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem cntbStep : Step program := by
  intro c hc real inst x pc s ready ctx
  have run (b : Bool) (hb : featureAt s.regs .FEAT_BTI = b) :
      (IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (encode x) :
        IsaWitness.ModelIface.Model.SailM Unit) s =
        (IsaWitness.Forms.Impl.BtiStep.decodePrefix 1346 []
          (IsaWitness.Forms.Impl.Forms.Sve.Cntb.body b x)).run s := by
    have h := step_cntb (real := real) (routes .cntb) (encode x) pc s b ready hb (encode_mask x)
    have i : fld (encode x) 16 4 = x.imm4 := field_imm4 x
    have p : fld (encode x) 5 5 = x.pattern := field_pattern x
    have d : fld (encode x) 0 5 = x.rd := field_rd x
    rw [i, p, d] at h
    exact h
  rcases List.mem_cons.mp hc with rfl | h
  · exact run false (by simpa [Atom.holds] using ctx (.feature .FEAT_BTI false) (List.Mem.head _))
  · rw [List.mem_singleton.mp h] at ctx ⊢
    exact run true (by simpa [Atom.holds] using ctx (.feature .FEAT_BTI true) (List.Mem.head _))

theorem cntbFacts : ProgramFacts program := facts cntbStep

theorem cntbSelected {w : BitVec 32} {floor : Option Int} {s : State}
    (hit : select w floor = some (.extra .cntb)) (ready : Ready .cntb s) :
    WordResult program w s :=
  cntbFacts.word (selectIff.mp hit).1 ready

end IsaWitness.Std.SveV1
