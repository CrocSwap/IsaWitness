#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorTransfer (ALL 9 forms!)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

def port_vt(path, ns="namespace IsaWitness.Std.Forms.VectorTransfer"):
    s = mech_port_body(strip_ns(git_show(path), ns))
    s = (s
        .replace("v10RangeFoldRun ", "v10RangeFoldRunN ")
        .replace("Regs.x_read8_total_spec", "hGPR.x_read8_total_spec")
        .replace("Regs.x_read16_total_spec", "hGPR.x_read16_total_spec")
        .replace("Regs.x_read32_total_spec", "hGPR.x_read32_total_spec")
        .replace("Regs.x_read64_total_spec", "hGPR.x_read64_total_spec")
        .replace("Regs.x_write32_total_spec", "hGPR.x_write32_total_spec")
        .replace("Regs.x_write64_total_spec", "hGPR.x_write64_total_spec")
        .replace("RangeFold.runRelated", "v10RangeFoldRelated")
        .replace("Regime.bump_regs", "bump_regs")
        .replace("checkAdvSimd_run", "hSA.checkAdvSimd_run")
        .replace("checkFpen_run", "hSA.checkFpen_run")
        .replace("GprResult.run", "hGprRes.run")
        .replace("fold_packed ", "shape_fold_packed (.vector ")
    )
    return s

cg_defs = port_vt("IsaWitness/Std/Arch/VectorTransfer/CopyGeometry/Defs.lean")
cg_prog = port_vt("IsaWitness/Std/Forms/VectorTransfer/CopyGeometry.lean")
cc_defs = port_vt("IsaWitness/Std/Forms/VectorTransfer/CopyCases/Defs.lean")
cc_prog = port_vt("IsaWitness/Std/Forms/VectorTransfer/CopyCases.lean")
dp_defs = port_vt("IsaWitness/Std/Arch/VectorTransfer/DupProgram/Defs.lean")
dp_prog = port_vt("IsaWitness/Std/Forms/VectorTransfer/DupProgram.lean")
cp_defs = port_vt("IsaWitness/Std/Arch/VectorTransfer/CopyProgram/Defs.lean")
cp_rg   = port_vt("IsaWitness/Std/Arch/VectorTransfer/CopyProgram/ReadGeneral.lean")
cp_prog = port_vt("IsaWitness/Std/Forms/VectorTransfer/CopyProgram.lean")
mp_defs = port_vt("IsaWitness/Std/Forms/VectorTransfer/MoveProgram/Defs.lean")
mp_prog = port_vt("IsaWitness/Std/Forms/VectorTransfer/MoveProgram.lean")
tp_defs = port_vt("IsaWitness/Std/Forms/VectorTransfer/TableProgram/Defs.lean")
tp_prog = port_vt("IsaWitness/Std/Forms/VectorTransfer/TableProgram.lean")

# Strip coversVectorReads, agreeGeneral, Source.value_agree, and moveProg_reads (unused in rewrite)
import re
cp_prog = re.sub(r"theorem coversVectorReads.*?(?=\n(?:private |noncomputable |theorem |def |$))", "", cp_prog, flags=re.S)
cp_prog = re.sub(r"private theorem agreeGeneral.*?(?=\n(?:private |noncomputable |theorem |def |$))", "", cp_prog, flags=re.S)
cp_prog = re.sub(r"theorem Source\.value_agree.*?(?=\n(?:private |noncomputable |theorem |def |$))", "", cp_prog, flags=re.S)
mp_prog = re.sub(r"(?:private )?theorem moveProg_reads.*?(?=\n(?:private |noncomputable |theorem |def |$))", "", mp_prog, flags=re.S)

# Fix fold_packed and RangeFold in DupProgram & TableProgram
tp_prog = tp_prog.replace("shape_fold_packed (.vector ", "fold_packed ")
dp_prog = dp_prog.replace("shape_fold_packed (.vector ", "fold_packed ").replace("v10RangeFoldRunN ", "v10RangeFoldRun ")

kernel_txt = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorTransfer` (all 9 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel

variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem bump_regs (k : Nat) (s : State) : (bumpState k s).regs = s.regs := rfl

private theorem v10RangeFoldRelated {{β γ : Type}} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : γ → Nat → γ) (embed : γ → β) (init : γ) (s : State)
    (ok : ∀ (i : Nat), i < n → ∀ c, body i (embed c) s = .ok (.yield (embed (step c i))) s) :
    (forIn (m := SailM) (RangeFold.bounds n) (embed init) body) s =
      .ok (embed ((List.range' 0 n).foldl step init)) s :=
  hRF.runIndexed n body step (fun _ => embed) init s ok

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

{cg_defs}

{cg_prog}

{cc_defs}

{cc_prog}

{dp_defs}

{dp_prog}

{cp_defs}

{cp_rg}

{cp_prog}

{mp_defs}

{mp_prog}

{tp_defs}

{tp_prog}

end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorTransferKernel.lean", "w").write(kernel_txt)
print("Generated VectorTransferKernel")
