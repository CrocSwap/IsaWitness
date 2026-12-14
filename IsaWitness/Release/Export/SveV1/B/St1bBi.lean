/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.PhaseZero
public import IsaWitness.Release.Export.SveV1.R
public import IsaWitness.Forms.Export.SveV1.B.Programs
import IsaWitness.ModelIface.Decode.Export.SveV1.B
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.Std.SveV1.St1bBi
open IsaWitness.ModelIface.Decode.SveV1
open IsaWitness.ModelIface.Decode.SimdRouting (fld)
open IsaWitness.Forms.Impl.Forms.Sve.St1bBi
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem st1bBiStep : Step program := by
  intro c hc real inst x pc s ready ctx
  have run (b : Bool) (hb : featureAt s.regs .FEAT_BTI = b) :
      (IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (encode x) :
        IsaWitness.ModelIface.Model.SailM Unit) s =
        (IsaWitness.Forms.Impl.BtiStep.decodePrefix 2148 []
          (IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body b x)).run s := by
    rw [(routes .st1bBi (encode x) (encode_mask x)).dispatch real pc s (decide_eq_true ready.seeLt)]
    let t : State := { s with regs := Register.SEE.set 2148 s.regs }
    have cfg : MemStep.MemReady t :=
      ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.aa64el0,
        ready.securityEncoding, ready.implementationParameters⟩
    have hpg : fld (encode x) 10 3 = x.pg := field_pg x
    have hrn : fld (encode x) 5 5 = x.rn := field_rn x
    have hzt : fld (encode x) 0 5 = x.zt := field_zt x
    have himm4 : fld (encode x) 16 4 = x.imm4 := field_imm4 x
    have hsize : fld (encode x) 21 2 = x.size := field_size x
    have hz : fld (encode x) 23 2 = 0#2 := by
      change (encode x).extractLsb' 23 2 = _
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
      omega
    have eq : handler (encode x) .st1bBi = decodeBody x := by
      simp only [handler, hpg, hrn, hzt, himm4, hsize, hz, decodeBody]
    rw [eq]
    exact decode_eq x t b cfg hb
  rcases List.mem_cons.mp hc with rfl | h
  · exact run false (by simpa [Atom.holds] using ctx (.feature .FEAT_BTI false) (List.Mem.head _))
  · rw [List.mem_singleton.mp h] at ctx ⊢
    exact run true (by simpa [Atom.holds] using ctx (.feature .FEAT_BTI true) (List.Mem.head _))

theorem st1bBiFacts : ProgramFacts program := facts st1bBiStep

theorem st1bBiSelected {w : BitVec 32} {floor : Option Int} {s : State}
    (hit : select w floor = some (.extra .st1bBi)) (ready : Ready .st1bBi s) :
    WordResult program w s :=
  st1bBiFacts.word (selectIff.mp hit).1 ready

end IsaWitness.Std.SveV1
