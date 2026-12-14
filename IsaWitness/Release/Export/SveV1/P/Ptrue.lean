/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.PhaseZero
public import IsaWitness.Release.Export.SveV1.R
public import IsaWitness.Forms.Export.SveV1.P.Ptrue
import IsaWitness.ModelIface.Decode.Export.SveV1.P.Ptrue
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.Std.SveV1.Ptrue
open IsaWitness.ModelIface.Decode.SveV1
open IsaWitness.ModelIface.Decode.SimdRouting (fld)
open IsaWitness.Forms.Impl.Forms.Sve.Ptrue
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem ptrueStep : Step program := by
  intro c hc real inst x pc s ready ctx
  have run (b : Bool) (hb : featureAt s.regs .FEAT_BTI = b) :
      (IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (encode x) :
        IsaWitness.ModelIface.Model.SailM Unit) s =
        (IsaWitness.Forms.Impl.BtiStep.decodePrefix 1456 []
          (IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body b x)).run s := by
    rw [(routes .ptrue (encode x) (encode_mask x)).dispatch real pc s (decide_eq_true ready.seeLt)]
    let t : State := { s with regs := Register.SEE.set 1456 s.regs }
    have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
        ready.implementationParameters⟩
    have i : fld (encode x) 22 2 = x.size := field_size x
    have a : fld (encode x) 16 1 = 0#1 := field_op x
    have n : fld (encode x) 5 5 = x.pattern := field_pattern x
    have d : fld (encode x) 0 4 = x.pd := field_pd x
    have eq : handler (encode x) .ptrue = decodeBody x := by
      simp only [handler, i, a, n, d, decodeBody]
    rw [eq]
    exact decode_eq x t b cfg hb
  rcases List.mem_cons.mp hc with rfl | h
  · exact run false (by simpa [Atom.holds] using ctx (.feature .FEAT_BTI false) (List.Mem.head _))
  · rw [List.mem_singleton.mp h] at ctx ⊢
    exact run true (by simpa [Atom.holds] using ctx (.feature .FEAT_BTI true) (List.Mem.head _))

theorem ptrueFacts : ProgramFacts program := facts ptrueStep

theorem ptrueSelected {w : BitVec 32} {floor : Option Int} {s : State}
    (hit : select w floor = some (.extra .ptrue)) (ready : Ready .ptrue s) :
    WordResult program w s :=
  ptrueFacts.word (selectIff.mp hit).1 ready

end IsaWitness.Std.SveV1
