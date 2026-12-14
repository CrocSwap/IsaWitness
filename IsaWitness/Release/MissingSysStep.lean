/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Decode.Export.MissingSys
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-!
# Closure of `Forms.Export.Inventory.MissingSysStep` (D909)

Connects the 11 exported `step_*` theorems from `ModelIface.Decode.Export.MissingSys` to
`Forms.Export.Inventory.MissingSysStep`, closing `MissingSysValid @CensusEncQV2 S3ViewQuiet`
for `Release.Signed`.
-/

set_option autoImplicit false
namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Forms.System.Missing11 IsaWitness.Forms.Export.Inventory

private theorem eodCases_bti {F : Type} {D : Bool → F → Prog} {see : Int}
    {c : Case F} {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ IsaWitness.Forms.Impl.EodCases.cases D see []) (hctx : c.ctx.Holds r) :
    (c = IsaWitness.Forms.Impl.EodCases.caseB D see [] false ∧
      featureAt r .FEAT_BTI = false) ∨
    (c = IsaWitness.Forms.Impl.EodCases.caseB D see [] true ∧
      featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · right; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  cases hc

public theorem missingSysStep_inst : MissingSysStep where
  step f d hd := by
    unfold missingSysData at hd
    split at hd <;> cases hd <;> dsimp only [FormData.Step]
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_dcps1 x.imm16 pc s false ready hb
          (Dcps1.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_dcps1 x.imm16 pc s true ready hb
          (Dcps1.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_dcps2 x.imm16 pc s false ready hb
          (Dcps2.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_dcps2 x.imm16 pc s true ready hb
          (Dcps2.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_dcps3 x.imm16 pc s false ready hb
          (Dcps3.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_dcps3 x.imm16 pc s true ready hb
          (Dcps3.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_wfet x.rd pc s false ready hb
          (Wfet.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_wfet x.rd pc s true ready hb
          (Wfet.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_wfit x.rd pc s false ready hb
          (Wfit.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_wfit x.rd pc s true ready hb
          (Wfit.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_sys x.op1 x.crn x.crm x.op2 x.rt pc s false
          ready hb (Sys.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_sys x.op1 x.crn x.crm x.op2 x.rt pc s true
          ready hb (Sys.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_sysl x.op1 x.crn x.crm x.op2 x.rt pc s false
          ready hb (Sysl.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_sysl x.op1 x.crn x.crm x.op2 x.rt pc s true
          ready hb (Sysl.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_sysp x.op1 x.crn x.crm x.op2 x.rt pc s false
          ready hb (Sysp.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_sysp x.op1 x.crn x.crm x.op2 x.rt pc s true
          ready hb (Sysp.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_mrs x.o0 x.op1 x.crn x.crm x.op2 x.rt pc s false
          ready hb (Mrs.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_mrs x.o0 x.op1 x.crn x.crm x.op2 x.rt pc s true
          ready hb (Mrs.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_msr x.o0 x.op1 x.crn x.crm x.op2 x.rt pc s false
          ready hb (Msr.extra_ok.encode_mask x)
      · exact IsaWitness.Export.MissingSys.step_msr x.o0 x.op1 x.crn x.crm x.op2 x.rt pc s true
          ready hb (Msr.extra_ok.encode_mask x)
    · intro c hc real _ x pc s ready hctx
      rcases eodCases_bti hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact IsaWitness.Export.MissingSys.step_msr_imm x.val.op1 x.val.crm x.val.op2 pc s false
          ready hb (MsrImmediate.extra_ok.encode_mask x) x.property.1 x.property.2
      · exact IsaWitness.Export.MissingSys.step_msr_imm x.val.op1 x.val.crm x.val.op2 pc s true
          ready hb (MsrImmediate.extra_ok.encode_mask x) x.property.1 x.property.2

end IsaWitness.Release
