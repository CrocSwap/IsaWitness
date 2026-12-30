/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPImmediate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPRegister.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit

/-!
# Pure data definitions for `ModelIface.Decode.FormsStep.SimdFp*` (D1062)

Self-contained copy of the 21 SimdFp Load/Store form `Fields`, `encode`, `program`, and
`LdstKit` program helpers with zero `IsaWitness.Forms.*` imports (C2/C7/C8).
Joined to `Forms.Export` in `Release/FormsStep/SimdFp.lean`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpData
open IsaWitness.Std IsaWitness.ModelIface

def BtiDecodeEq (f : Form) {F : Type} (enc : F → BitVec 32) (prog : F → Prog) : Prop :=
  ∀ (bti : Bool) (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    UserReady f s → featureAt s.regs .FEAT_BTI = bti →
    IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc x) s =
      (BtiStep.decodePrefix f.seeIndex [] (EodCases.eodW bti (prog x))).run s

def EodDecodeEq (f : Form) {F : Type} (enc : F → BitVec 32) (D : Bool → F → Prog) : Prop :=
  ∀ (bti : Bool) (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    UserReady f s → featureAt s.regs .FEAT_BTI = bti →
    IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc x) s =
      (BtiStep.decodePrefix f.seeIndex [] (D bti x)).run s

namespace LdstKit
open IsaWitness.Std.LdstKit

export IsaWitness.Std.LdstKit (VectorTransferSize VectorPairSize VectorPairAddressing
  VectorImmediateMode speGPR speSIMDFP speSIMDFPTail baseProg structureOp setSP setX
  registerShift pairPrefix readVectorPair pairUnknown writeVectorPair ldrVectorPairProg
  vectorPairExit)

inductive PairAction where
  | transfer (unknown : Bool)
  | undefined
  | stop

def pairAction (rank : Int) : PairAction :=
  if (Model.Int.toNatChecked rank == 0) = true then PairAction.stop
  else if (Model.Int.toNatChecked rank == 1) = true then PairAction.undefined
  else PairAction.transfer true

def storeVectorThen (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog) : Prog :=
  Prog.peek (SimdReg.readV rt size.bits) fun (v : BitVec size.bits) =>
    Prog.call (fun (_ : State) => Call.mem (Mem.Call.write address size.bytes acc v))
      fun (_ : Unit) => k

def storeVector (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) : Prog :=
  storeVectorThen size rt address acc speSIMDFPTail

def loadVectorThen (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog) : Prog :=
  Prog.call (fun (_ : State) => Call.mem (Mem.Call.read address size.bytes acc))
    fun (v : BitVec (size.bytes * 8)) =>
      Prog.thenProg (SimdReg.writeV (n := size.bytes * 8) rt fun (_ : Model.Regs) => v) k

def loadVector (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) : Prog :=
  loadVectorThen size rt address acc speSIMDFPTail

def vectorMemoryBaseProg (first second : Nat) (op : Model.MemOp) (rn : BitVec 5)
    (tagchecked : Bool) (adjust : Model.AccessDescriptor → Model.AccessDescriptor)
    (k : Model.AccessDescriptor → BitVec 64 → Prog) : Prog :=
  Prog.bump first
    (Prog.bump second
      (Mem.accASIMDProg op false tagchecked fun (acc : Model.AccessDescriptor) =>
        baseProg rn (k (adjust acc))))

def vectorImmediatePrefix (first second : Nat) (load : Model.MemOp) (rn : BitVec 5)
    (tagchecked : Bool) (k : Model.AccessDescriptor → BitVec 64 → Prog) : Prog :=
  SimdAccess.checkFpen (vectorMemoryBaseProg first second load rn tagchecked id k)

end LdstKit

def Forms.SimdFpUnsigned.transferSize (high : BitVec 1) (size : BitVec 2) :
    Option LdstKit.VectorTransferSize :=
  if (high == 1#1) = true then if (size == 0#2) = true then some LdstKit.VectorTransferSize.quad
      else none
  else if (size == 0#2) = true then some LdstKit.VectorTransferSize.byte
  else if (size == 1#2) = true then some LdstKit.VectorTransferSize.half
  else if (size == 2#2) = true then some LdstKit.VectorTransferSize.single
  else some LdstKit.VectorTransferSize.double


/-! ## SimdFpUnsigned -/

namespace Forms.SimdFpUnsigned.Ldr
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 12
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpUnsigned.Ldr

abbrev Forms.SimdFpUnsigned.Ldr.form :
    Form :=
  Form.ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned

namespace Forms.SimdFpUnsigned.Ldr
def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpUnsigned.Ldr

namespace Forms.SimdFpUnsigned.Str
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 12
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpUnsigned.Str

abbrev Forms.SimdFpUnsigned.Str.form :
    Form :=
  Form.str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned

namespace Forms.SimdFpUnsigned.Str
def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpUnsigned.Str

namespace Forms.SimdFpUnsigned.Ldr
def encode (x : Fields) : BitVec 32 := x.size +++ 61#6 +++ x.high +++ 1#1 +++ x.imm +++ x.rn +++
    x.rt
end Forms.SimdFpUnsigned.Ldr

namespace Forms.SimdFpUnsigned.Str
def encode (x : Fields) : BitVec 32 := x.size +++ 61#6 +++ x.high +++ 0#1 +++ x.imm +++ x.rn +++
    x.rt
end Forms.SimdFpUnsigned.Str

def Forms.SimdFpUnsigned.offset :
    LdstKit.VectorTransferSize → BitVec 12 → BitVec 64 :=
  fun (size : LdstKit.VectorTransferSize) (imm : BitVec 12) => Model.BitVec.zeroExtend imm 64 <<<
      (↑size.scale : Int)

abbrev LdstKit.vectorUnsignedPrefix :
    Model.MemOp → BitVec 5 → (Model.AccessDescriptor → BitVec 64 → Prog) → Prog :=
  fun (load : Model.MemOp) (rn : BitVec 5) (k : Model.AccessDescriptor → BitVec 64 → Prog) =>
    LdstKit.vectorImmediatePrefix 4460 4461 load rn (rn.toNat != 31) k

def LdstKit.ldrVectorUProg :
    LdstKit.VectorTransferSize → BitVec 5 → Fin 32 → BitVec 64 → Prog :=
  fun (size : LdstKit.VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) =>
    LdstKit.vectorUnsignedPrefix Model.MemOp.MemOp_LOAD rn fun (acc : Model.AccessDescriptor) (base
        : BitVec 64) =>
      LdstKit.loadVector size rt (base + offset) acc

def LdstKit.strVectorUProg :
    LdstKit.VectorTransferSize → BitVec 5 → Fin 32 → BitVec 64 → Prog :=
  fun (size : LdstKit.VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) =>
    LdstKit.vectorUnsignedPrefix Model.MemOp.MemOp_STORE rn fun (acc : Model.AccessDescriptor)
        (base : BitVec 64) =>
      LdstKit.storeVector size rt (base + offset) acc

def Forms.SimdFpUnsigned.Ldr.program :
    Forms.SimdFpUnsigned.Ldr.Fields → Prog :=
  fun (x : Forms.SimdFpUnsigned.Ldr.Fields) =>
    match Forms.SimdFpUnsigned.transferSize x.high x.size with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some size =>
      LdstKit.ldrVectorUProg size x.rn (Forms.SimdFpUnsigned.Ldr.target x.rt)
          (Forms.SimdFpUnsigned.offset size x.imm)

def Forms.SimdFpUnsigned.Str.program :
    Forms.SimdFpUnsigned.Str.Fields → Prog :=
  fun (x : Forms.SimdFpUnsigned.Str.Fields) =>
    match Forms.SimdFpUnsigned.transferSize x.high x.size with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some size =>
      LdstKit.strVectorUProg size x.rn (Forms.SimdFpUnsigned.Str.target x.rt)
          (Forms.SimdFpUnsigned.offset size x.imm)

/-! ## SimdFpLiteral -/

namespace Forms.SimdFpLiteral
structure Fields where
  opc : BitVec 2
  imm : BitVec 19
  rt : BitVec 5
end Forms.SimdFpLiteral

abbrev Forms.SimdFpLiteral.form :
    Form :=
  Form.ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp

def Forms.SimdFpLiteral.offset :
    BitVec 19 → BitVec 64 :=
  fun (imm : BitVec 19) => sign_extend (imm +++ 0#2) 64

namespace Forms.SimdFpLiteral
def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpLiteral

def Forms.SimdFpLiteral.encode :
    Forms.SimdFpLiteral.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpLiteral.Fields) => x.opc +++ 28#6 +++ x.imm +++ x.rt

def Forms.SimdFpLiteral.transferSize :
    BitVec 2 → Option LdstKit.VectorPairSize :=
  fun (opc : BitVec 2) =>
    if (opc == 0#2) = true then some LdstKit.VectorPairSize.single
    else
      if (opc == 1#2) = true then some LdstKit.VectorPairSize.double
      else if (opc == 2#2) = true then some LdstKit.VectorPairSize.quad else none

def LdstKit.vectorLiteralProg :
    LdstKit.VectorPairSize → Fin 32 → BitVec 64 → Prog :=
  fun (size : LdstKit.VectorPairSize) (rt : Fin 32) (offset : BitVec 64) =>
    Prog.peek (fun (r : Model.Regs) => r._PC + offset) fun (address : BitVec 64) =>
      SimdAccess.checkFpen
        (Mem.accASIMDProg Model.MemOp.MemOp_LOAD false false (LdstKit.loadVector size.transfer rt
            address))

def Forms.SimdFpLiteral.program :
    Forms.SimdFpLiteral.Fields → Prog :=
  fun (x : Forms.SimdFpLiteral.Fields) =>
    match Forms.SimdFpLiteral.transferSize x.opc with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some w =>
        LdstKit.vectorLiteralProg w (Forms.SimdFpLiteral.target x.rt) (Forms.SimdFpLiteral.offset
        x.imm)

/-! ## SimdFpOrdered -/

namespace Forms.SimdFpOrdered.Ldapur
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpOrdered.Ldapur

abbrev Forms.SimdFpOrdered.Ldapur.form :
    Form :=
  Form.ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered

namespace Forms.SimdFpOrdered.Stlur
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpOrdered.Stlur

abbrev Forms.SimdFpOrdered.Stlur.form :
    Form :=
  Form.stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered

def Mem.markASIMDAcqRel :
    Model.MemOp → Model.AccessDescriptor → Model.AccessDescriptor :=
  fun (op : Model.MemOp) (acc : Model.AccessDescriptor) =>
    { acctype := acc.acctype, el := acc.el, ss := acc.ss, acqsc := acc.acqsc,
      acqpc := op == Model.MemOp.MemOp_LOAD,
      relsc := op == Model.MemOp.MemOp_STORE, limitedordered := acc.limitedordered,
      exclusive := acc.exclusive,
      atomicop := acc.atomicop, modop := acc.modop, nontemporal := acc.nontemporal,
      read := acc.read, write := acc.write,
      cacheop := acc.cacheop, opscope := acc.opscope, cachetype := acc.cachetype, pan := acc.pan,
      transactional := acc.transactional, nonfault := acc.nonfault, firstfault := acc.firstfault,
      first := acc.first,
      contiguous := acc.contiguous, streamingsve := acc.streamingsve, ls64 := acc.ls64,
      mops := acc.mops, rcw := acc.rcw,
      rcws := acc.rcws, toplevel := acc.toplevel, varange := acc.varange, a32lsmd := acc.a32lsmd,
      tagchecked := acc.tagchecked, tagaccess := acc.tagaccess, mpam := acc.mpam,
      noret := acc.noret }

def Forms.SimdFpOrdered.Ldapur.encode :
    Forms.SimdFpOrdered.Ldapur.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpOrdered.Ldapur.Fields) => x.size +++ 29#6 +++ x.high +++ 2#2 +++ x.imm +++
      2#2 +++ x.rn +++ x.rt

def Forms.SimdFpOrdered.Stlur.encode :
    Forms.SimdFpOrdered.Stlur.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpOrdered.Stlur.Fields) => x.size +++ 29#6 +++ x.high +++ 0#2 +++ x.imm +++
      2#2 +++ x.rn +++ x.rt

namespace Forms.SimdFpOrdered
def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpOrdered

def LdstKit.orderedVectorProg :
    LdstKit.VectorTransferSize → Bool → BitVec 5 → Fin 32 → BitVec 64 → Prog :=
  fun (size : LdstKit.VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32) (offset :
      BitVec 64) =>
    SimdAccess.checkAdvSimd
      (LdstKit.vectorMemoryBaseProg 4428 4429 (LdstKit.structureOp load) rn (rn.toNat != 31)
        (Mem.markASIMDAcqRel (LdstKit.structureOp load)) fun (acc : Model.AccessDescriptor) (base :
            BitVec 64) =>
        if load = true then LdstKit.loadVector size rt (base + offset) acc
        else LdstKit.storeVector size rt (base + offset) acc)

def Forms.SimdFpOrdered.orderedProg :
    Bool → BitVec 5 → BitVec 5 → BitVec 9 → Option LdstKit.VectorTransferSize → Prog :=
  fun (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9) (size : Option
      LdstKit.VectorTransferSize) =>
    match size with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some w =>
        LdstKit.orderedVectorProg w load rn (Forms.SimdFpOrdered.target rt) (sign_extend imm 64)

def Forms.SimdFpOrdered.Ldapur.program :
    Forms.SimdFpOrdered.Ldapur.Fields → Prog :=
  fun (x : Forms.SimdFpOrdered.Ldapur.Fields) =>
    Forms.SimdFpOrdered.orderedProg true x.rn x.rt x.imm (Forms.SimdFpUnsigned.transferSize x.high
        x.size)

def Forms.SimdFpOrdered.Stlur.program :
    Forms.SimdFpOrdered.Stlur.Fields → Prog :=
  fun (x : Forms.SimdFpOrdered.Stlur.Fields) =>
    Forms.SimdFpOrdered.orderedProg false x.rn x.rt x.imm (Forms.SimdFpUnsigned.transferSize x.high
        x.size)

/-! ## SimdFpRegister -/

namespace Forms.SimdFpRegister.Ldr
structure Fields where
  size : BitVec 2
  high : BitVec 1
  rm : BitVec 5
  optionBits : BitVec 3
  scaleBit : BitVec 1
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpRegister.Ldr

abbrev Forms.SimdFpRegister.Ldr.form :
    Form :=
  Form.ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register

namespace Forms.SimdFpRegister.Str
structure Fields where
  size : BitVec 2
  high : BitVec 1
  rm : BitVec 5
  optionBits : BitVec 3
  scaleBit : BitVec 1
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpRegister.Str

abbrev Forms.SimdFpRegister.Str.form :
    Form :=
  Form.str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register

def Forms.SimdFpRegister.optionInvalid :
    BitVec 3 → Bool :=
  fun (bits : BitVec 3) =>
    BitVec.setWidth (w := [Model.BitVec.access bits 1].length) 1 (Model.BitVec.join1
        [Model.BitVec.access bits 1]) == 0#1

def LdstKit.registerMemOp :
    Bool → Model.MemOp :=
  fun (load : Bool) => if load = true then Model.MemOp.MemOp_LOAD else Model.MemOp.MemOp_STORE

def Forms.SimdFpRegister.Ldr.encode :
    Forms.SimdFpRegister.Ldr.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpRegister.Ldr.Fields) =>
    x.size +++ 60#6 +++ x.high +++ 3#2 +++ x.rm +++ x.optionBits +++ x.scaleBit +++ 2#2 +++ x.rn
        +++ x.rt

def Forms.SimdFpRegister.Str.encode :
    Forms.SimdFpRegister.Str.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpRegister.Str.Fields) =>
    x.size +++ 60#6 +++ x.high +++ 1#2 +++ x.rm +++ x.optionBits +++ x.scaleBit +++ 2#2 +++ x.rn
        +++ x.rt

namespace Forms.SimdFpRegister
def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpRegister

def LdstKit.registerVectorProg :
    LdstKit.VectorTransferSize → Bool → BitVec 5 → BitVec 5 → Fin 32 → Model.ExtendType → Bool →
        Prog :=
  fun (size : LdstKit.VectorTransferSize) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32) (ext :
      Model.ExtendType)
      (scaled : Bool) =>
    Prog.peek
      (fun (r : Model.Regs) =>
        LoadStoreRegKit.regValue ext (LdstKit.registerShift size scaled)
          (IsaWitness.Std.Forms.AddSubShift.rd64
            rm r))
      fun (offset : BitVec 64) =>
      BtiStep.bumps IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit.extendSites
        (LdstKit.vectorImmediatePrefix 4578 4579 (LdstKit.registerMemOp load) rn true
          fun (acc : Model.AccessDescriptor) (base : BitVec 64) =>
          if load = true then LdstKit.loadVector size rt (base + offset) acc
          else LdstKit.storeVector size rt (base + offset) acc)

def Forms.SimdFpRegister.registerProg :
    Bool → BitVec 5 → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 → Option LdstKit.VectorTransferSize
        → Prog :=
  fun (load : Bool) (rn rm rt : BitVec 5) (optionBits : BitVec 3) (scaleBit : BitVec 1)
      (size : Option LdstKit.VectorTransferSize) =>
    match size with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some w =>
      if Forms.SimdFpRegister.optionInvalid optionBits = true then
        Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
      else
        LdstKit.registerVectorProg w load rn rm (Forms.SimdFpRegister.target rt)
            (IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit.kind optionBits)
          (scaleBit == 1#1)

def Forms.SimdFpRegister.Ldr.program :
    Forms.SimdFpRegister.Ldr.Fields → Prog :=
  fun (x : Forms.SimdFpRegister.Ldr.Fields) =>
    Forms.SimdFpRegister.registerProg true x.rn x.rm x.rt x.optionBits x.scaleBit
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

def Forms.SimdFpRegister.Str.program :
    Forms.SimdFpRegister.Str.Fields → Prog :=
  fun (x : Forms.SimdFpRegister.Str.Fields) =>
    Forms.SimdFpRegister.registerProg false x.rn x.rm x.rt x.optionBits x.scaleBit
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

/-! ## SimdFpImmediate -/

namespace Forms.SimdFpImmediate.LdrPost
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpImmediate.LdrPost

abbrev Forms.SimdFpImmediate.LdrPost.form :
    Form :=
  Form.ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx

namespace Forms.SimdFpImmediate.LdrPre
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpImmediate.LdrPre

abbrev Forms.SimdFpImmediate.LdrPre.form :
    Form :=
  Form.ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx

namespace Forms.SimdFpImmediate.Ldur
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpImmediate.Ldur

abbrev Forms.SimdFpImmediate.Ldur.form :
    Form :=
  Form.ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal

namespace Forms.SimdFpImmediate.StrPost
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpImmediate.StrPost

abbrev Forms.SimdFpImmediate.StrPost.form :
    Form :=
  Form.str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx

namespace Forms.SimdFpImmediate.StrPre
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpImmediate.StrPre

abbrev Forms.SimdFpImmediate.StrPre.form :
    Form :=
  Form.str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx

namespace Forms.SimdFpImmediate.Stur
structure Fields where
  size : BitVec 2
  high : BitVec 1
  imm : BitVec 9
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpImmediate.Stur

abbrev Forms.SimdFpImmediate.Stur.form :
    Form :=
  Form.stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal

def Forms.SimdFpImmediate.LdrPost.encode :
    Forms.SimdFpImmediate.LdrPost.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpImmediate.LdrPost.Fields) => x.size +++ 60#6 +++ x.high +++ 2#2 +++ x.imm
      +++ 1#2 +++ x.rn +++ x.rt

def Forms.SimdFpImmediate.LdrPre.encode :
    Forms.SimdFpImmediate.LdrPre.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpImmediate.LdrPre.Fields) => x.size +++ 60#6 +++ x.high +++ 2#2 +++ x.imm +++
      3#2 +++ x.rn +++ x.rt

def Forms.SimdFpImmediate.Ldur.encode :
    Forms.SimdFpImmediate.Ldur.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpImmediate.Ldur.Fields) => x.size +++ 60#6 +++ x.high +++ 2#2 +++ x.imm +++
      0#2 +++ x.rn +++ x.rt

def Forms.SimdFpImmediate.StrPost.encode :
    Forms.SimdFpImmediate.StrPost.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpImmediate.StrPost.Fields) => x.size +++ 60#6 +++ x.high +++ 0#2 +++ x.imm
      +++ 1#2 +++ x.rn +++ x.rt

def Forms.SimdFpImmediate.StrPre.encode :
    Forms.SimdFpImmediate.StrPre.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpImmediate.StrPre.Fields) => x.size +++ 60#6 +++ x.high +++ 0#2 +++ x.imm +++
      3#2 +++ x.rn +++ x.rt

def Forms.SimdFpImmediate.Stur.encode :
    Forms.SimdFpImmediate.Stur.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpImmediate.Stur.Fields) => x.size +++ 60#6 +++ x.high +++ 0#2 +++ x.imm +++
      0#2 +++ x.rn +++ x.rt

namespace Forms.SimdFpImmediate
def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpImmediate

namespace LdstKit
open IsaWitness.Std.LdstKit
def signedVectorProg (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool) (rn :
    BitVec 5)
    (rt : Fin 32) (offset : BitVec 64) : Prog :=
  vectorImmediatePrefix mode.first mode.second (if load then .MemOp_LOAD else .MemOp_STORE) rn
      (mode.tag rn)
    (fun acc base =>
      let transfer := mode.addressing.accessAddress base offset
      let tail := vectorPairExit mode.addressing rn (base + offset)
      if load then loadVectorThen size rt transfer acc tail else storeVectorThen size rt transfer
          acc tail)
end LdstKit

def Forms.SimdFpImmediate.immediateProg :
    LdstKit.VectorImmediateMode → Bool → BitVec 5 → BitVec 5 → BitVec 9 → Option
        LdstKit.VectorTransferSize → Prog :=
  fun (mode : LdstKit.VectorImmediateMode) (load : Bool) (rt rn : BitVec 5) (imm : BitVec 9)
      (size : Option LdstKit.VectorTransferSize) =>
    match size with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some w =>
        LdstKit.signedVectorProg mode w load rn (Forms.SimdFpImmediate.target rt) (sign_extend imm
        64)

def Forms.SimdFpImmediate.LdrPost.program :
    Forms.SimdFpImmediate.LdrPost.Fields → Prog :=
  fun (x : Forms.SimdFpImmediate.LdrPost.Fields) =>
    Forms.SimdFpImmediate.immediateProg LdstKit.VectorImmediateMode.postIndexed true x.rt x.rn x.imm
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

def Forms.SimdFpImmediate.LdrPre.program :
    Forms.SimdFpImmediate.LdrPre.Fields → Prog :=
  fun (x : Forms.SimdFpImmediate.LdrPre.Fields) =>
    Forms.SimdFpImmediate.immediateProg LdstKit.VectorImmediateMode.preIndexed true x.rt x.rn x.imm
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

def Forms.SimdFpImmediate.Ldur.program :
    Forms.SimdFpImmediate.Ldur.Fields → Prog :=
  fun (x : Forms.SimdFpImmediate.Ldur.Fields) =>
    Forms.SimdFpImmediate.immediateProg LdstKit.VectorImmediateMode.unscaled true x.rt x.rn x.imm
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

def Forms.SimdFpImmediate.StrPost.program :
    Forms.SimdFpImmediate.StrPost.Fields → Prog :=
  fun (x : Forms.SimdFpImmediate.StrPost.Fields) =>
    Forms.SimdFpImmediate.immediateProg LdstKit.VectorImmediateMode.postIndexed false x.rt x.rn
        x.imm
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

def Forms.SimdFpImmediate.StrPre.program :
    Forms.SimdFpImmediate.StrPre.Fields → Prog :=
  fun (x : Forms.SimdFpImmediate.StrPre.Fields) =>
    Forms.SimdFpImmediate.immediateProg LdstKit.VectorImmediateMode.preIndexed false x.rt x.rn x.imm
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

def Forms.SimdFpImmediate.Stur.program :
    Forms.SimdFpImmediate.Stur.Fields → Prog :=
  fun (x : Forms.SimdFpImmediate.Stur.Fields) =>
    Forms.SimdFpImmediate.immediateProg LdstKit.VectorImmediateMode.unscaled false x.rt x.rn x.imm
      (Forms.SimdFpUnsigned.transferSize x.high x.size)

/-! ## SimdFpPair -/

namespace Forms.SimdFpPair.Ldnp
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.Ldnp

abbrev Forms.SimdFpPair.Ldnp.form :
    Form :=
  Form.ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc

namespace Forms.SimdFpPair.LdpOffset
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.LdpOffset

abbrev Forms.SimdFpPair.LdpOffset.form :
    Form :=
  Form.ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset

namespace Forms.SimdFpPair.LdpPost
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.LdpPost

abbrev Forms.SimdFpPair.LdpPost.form :
    Form :=
  Form.ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx

namespace Forms.SimdFpPair.LdpPre
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.LdpPre

abbrev Forms.SimdFpPair.LdpPre.form :
    Form :=
  Form.ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx

namespace Forms.SimdFpPair.Stnp
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.Stnp

abbrev Forms.SimdFpPair.Stnp.form :
    Form :=
  Form.stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc

namespace Forms.SimdFpPair.StpOffset
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.StpOffset

abbrev Forms.SimdFpPair.StpOffset.form :
    Form :=
  Form.stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset

namespace Forms.SimdFpPair.StpPost
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.StpPost

abbrev Forms.SimdFpPair.StpPost.form :
    Form :=
  Form.stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx

namespace Forms.SimdFpPair.StpPre
structure Fields where
  opc : BitVec 2
  imm : BitVec 7
  rt2 : BitVec 5
  rn : BitVec 5
  rt : BitVec 5
end Forms.SimdFpPair.StpPre

abbrev Forms.SimdFpPair.StpPre.form :
    Form :=
  Form.stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx

def Forms.SimdFpPair.duplicates :
    BitVec 5 → BitVec 5 → Bool :=
  fun (rt rt2 : BitVec 5) => BEq.beq (α := Int) (↑rt.toNat : Int) (↑rt2.toNat : Int)

namespace Forms.SimdFpPair
def pairRegister (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩
end Forms.SimdFpPair

def Forms.SimdFpPair.Ldnp.encode :
    Forms.SimdFpPair.Ldnp.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.Ldnp.Fields) => x.opc +++ 177#8 +++ x.imm +++ x.rt2 +++ x.rn +++ x.rt

def Forms.SimdFpPair.LdpOffset.encode :
    Forms.SimdFpPair.LdpOffset.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.LdpOffset.Fields) => x.opc +++ 181#8 +++ x.imm +++ x.rt2 +++ x.rn +++
      x.rt

def Forms.SimdFpPair.LdpPost.encode :
    Forms.SimdFpPair.LdpPost.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.LdpPost.Fields) => x.opc +++ 179#8 +++ x.imm +++ x.rt2 +++ x.rn +++ x.rt

def Forms.SimdFpPair.LdpPre.encode :
    Forms.SimdFpPair.LdpPre.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.LdpPre.Fields) => x.opc +++ 183#8 +++ x.imm +++ x.rt2 +++ x.rn +++ x.rt

def Forms.SimdFpPair.Stnp.encode :
    Forms.SimdFpPair.Stnp.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.Stnp.Fields) => x.opc +++ 176#8 +++ x.imm +++ x.rt2 +++ x.rn +++ x.rt

def Forms.SimdFpPair.StpOffset.encode :
    Forms.SimdFpPair.StpOffset.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.StpOffset.Fields) => x.opc +++ 180#8 +++ x.imm +++ x.rt2 +++ x.rn +++
      x.rt

def Forms.SimdFpPair.StpPost.encode :
    Forms.SimdFpPair.StpPost.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.StpPost.Fields) => x.opc +++ 178#8 +++ x.imm +++ x.rt2 +++ x.rn +++ x.rt

def Forms.SimdFpPair.StpPre.encode :
    Forms.SimdFpPair.StpPre.Fields → BitVec 32 :=
  fun (x : Forms.SimdFpPair.StpPre.Fields) => x.opc +++ 182#8 +++ x.imm +++ x.rt2 +++ x.rn +++ x.rt

def Forms.SimdFpPair.pairSize :
    BitVec 2 → Option LdstKit.VectorPairSize :=
  fun (opc : BitVec 2) =>
    if (opc == 0#2) = true then some LdstKit.VectorPairSize.single
    else
      if (opc == 1#2) = true then some LdstKit.VectorPairSize.double
      else if (opc == 2#2) = true then some LdstKit.VectorPairSize.quad else none

def Forms.SimdFpPair.pairOffset :
    LdstKit.VectorPairSize → BitVec 7 → BitVec 64 :=
  fun (size : LdstKit.VectorPairSize) (imm : BitVec 7) => sign_extend imm 64 <<<
      (↑size.transfer.scale : Int)

def LdstKit.pairOverlap :
    Bool → (LdstKit.PairAction → Prog) → Prog :=
  fun (overlap : Bool) (k : LdstKit.PairAction → Prog) =>
    if overlap = true then Prog.choose 1197 (Undef.range 0 2) fun (rank : Int) => k
        (LdstKit.pairAction rank)
    else k (LdstKit.PairAction.transfer false)

def LdstKit.storeVectorPair :
    LdstKit.VectorTransferSize → Fin 32 → Fin 32 → BitVec 64 → Model.AccessDescriptor → Prog →
        Prog :=
  fun (size : LdstKit.VectorTransferSize) (rt rt2 : Fin 32) (address : BitVec 64) (acc :
      Model.AccessDescriptor)
      (next : Prog) =>
    Prog.peek (SimdReg.readV rt size.bits) fun (first : BitVec size.bits) =>
      Prog.peek (SimdReg.readV rt2 size.bits) fun (second : BitVec size.bits) =>
        Prog.call
          (fun (x : State) =>
            Call.mem (Mem.Call.write (Model.BitVec.addInt address 0) size.bytes acc first))
          fun (x : Unit) =>
          Prog.call
            (fun (x : State) =>
              Call.mem (Mem.Call.write (Model.BitVec.addInt address (↑size.bytes : Int)) size.bytes
                  acc second))
            fun (x : Unit) => next

def LdstKit.strVectorPairProg :
    LdstKit.VectorPairAddressing → LdstKit.VectorPairSize → BitVec 5 → Fin 32 → Fin 32 → BitVec 64
        → Prog :=
  fun (mode : LdstKit.VectorPairAddressing) (size : LdstKit.VectorPairSize) (rn : BitVec 5) (rt rt2
      : Fin 32)
      (offset : BitVec 64) =>
    LdstKit.pairPrefix mode Model.MemOp.MemOp_STORE rn fun (acc : Model.AccessDescriptor) (base :
        BitVec 64) =>
      LdstKit.storeVectorPair size.transfer rt rt2 (mode.accessAddress base offset) acc
        (LdstKit.vectorPairExit mode rn (base + offset))

def Forms.SimdFpPair.Stnp.program :
    Forms.SimdFpPair.Stnp.Fields → Prog :=
  fun (x : Forms.SimdFpPair.Stnp.Fields) =>
    match Forms.SimdFpPair.pairSize x.opc with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some size =>
      LdstKit.strVectorPairProg LdstKit.VectorPairAddressing.nonTemporal size x.rn
          (Forms.SimdFpPair.pairRegister x.rt)
        (Forms.SimdFpPair.pairRegister x.rt2) (Forms.SimdFpPair.pairOffset size x.imm)

def Forms.SimdFpPair.StpOffset.program :
    Forms.SimdFpPair.StpOffset.Fields → Prog :=
  fun (x : Forms.SimdFpPair.StpOffset.Fields) =>
    match Forms.SimdFpPair.pairSize x.opc with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some size =>
      LdstKit.strVectorPairProg LdstKit.VectorPairAddressing.offset size x.rn
          (Forms.SimdFpPair.pairRegister x.rt)
        (Forms.SimdFpPair.pairRegister x.rt2) (Forms.SimdFpPair.pairOffset size x.imm)

def Forms.SimdFpPair.StpPost.program :
    Forms.SimdFpPair.StpPost.Fields → Prog :=
  fun (x : Forms.SimdFpPair.StpPost.Fields) =>
    match Forms.SimdFpPair.pairSize x.opc with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some size =>
      LdstKit.strVectorPairProg LdstKit.VectorPairAddressing.postIndexed size x.rn
          (Forms.SimdFpPair.pairRegister x.rt)
        (Forms.SimdFpPair.pairRegister x.rt2) (Forms.SimdFpPair.pairOffset size x.imm)

def Forms.SimdFpPair.StpPre.program :
    Forms.SimdFpPair.StpPre.Fields → Prog :=
  fun (x : Forms.SimdFpPair.StpPre.Fields) =>
    match Forms.SimdFpPair.pairSize x.opc with
    | none => Prog.raise fun (x : State) => Model.exception.Error_Undefined ()
    | some size =>
      LdstKit.strVectorPairProg LdstKit.VectorPairAddressing.preIndexed size x.rn
          (Forms.SimdFpPair.pairRegister x.rt)
        (Forms.SimdFpPair.pairRegister x.rt2) (Forms.SimdFpPair.pairOffset size x.imm)

def Forms.SimdFpPair.pairDecodeProg :
    LdstKit.VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 → BitVec 7 → BitVec 2 → Bool →
        Prog :=
  fun (mode : LdstKit.VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec
      2) (bti : Bool) =>
    match Forms.SimdFpPair.pairSize opc with
    | none => EodCases.eodW bti (Prog.raise fun (x : State) => Model.exception.Error_Undefined ())
    | some size =>
      LdstKit.pairOverlap (Forms.SimdFpPair.duplicates rt rt2) fun (x : LdstKit.PairAction) =>
        match x with
        | LdstKit.PairAction.transfer unknown =>
          EodCases.eodW bti
            (LdstKit.ldrVectorPairProg mode size rn (Forms.SimdFpPair.pairRegister rt)
                (Forms.SimdFpPair.pairRegister rt2)
              (Forms.SimdFpPair.pairOffset size imm) unknown)
        | LdstKit.PairAction.undefined =>
          EodCases.eodW bti (Prog.raise fun (x : State) => Model.exception.Error_Undefined ())
        | LdstKit.PairAction.stop =>
          EodCases.eodW bti (Prog.raise fun (x : State) => Model.exception.Error_ExceptionTaken ())

def Forms.SimdFpPair.Ldnp.program :
    Bool → Forms.SimdFpPair.Ldnp.Fields → Prog :=
  fun (bti : Bool) (x : Forms.SimdFpPair.Ldnp.Fields) =>
    Forms.SimdFpPair.pairDecodeProg LdstKit.VectorPairAddressing.nonTemporal x.rn x.rt x.rt2 x.imm
        x.opc bti

def Forms.SimdFpPair.LdpOffset.program :
    Bool → Forms.SimdFpPair.LdpOffset.Fields → Prog :=
  fun (bti : Bool) (x : Forms.SimdFpPair.LdpOffset.Fields) =>
    Forms.SimdFpPair.pairDecodeProg LdstKit.VectorPairAddressing.offset x.rn x.rt x.rt2 x.imm x.opc
        bti

def Forms.SimdFpPair.LdpPost.program :
    Bool → Forms.SimdFpPair.LdpPost.Fields → Prog :=
  fun (bti : Bool) (x : Forms.SimdFpPair.LdpPost.Fields) =>
    Forms.SimdFpPair.pairDecodeProg LdstKit.VectorPairAddressing.postIndexed x.rn x.rt x.rt2 x.imm
        x.opc bti

def Forms.SimdFpPair.LdpPre.program :
    Bool → Forms.SimdFpPair.LdpPre.Fields → Prog :=
  fun (bti : Bool) (x : Forms.SimdFpPair.LdpPre.Fields) =>
    Forms.SimdFpPair.pairDecodeProg LdstKit.VectorPairAddressing.preIndexed x.rn x.rt x.rt2 x.imm
        x.opc bti


end IsaWitness.ModelIface.Decode.FormsStep.SimdFpData
