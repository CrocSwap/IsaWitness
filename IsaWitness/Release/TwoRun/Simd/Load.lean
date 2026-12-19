/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.LoadPrefix
public import IsaWitness.Release.TwoRun.Simd.Decode
public import IsaWitness.Release.FormsStep.SimdFpImmediate

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Forms.Impl.Forms.SimdFpImmediate (target)
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
open IsaWitness.Forms.Impl.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Release.FormsStep.SimdFpImmediate (step_simdfp_ldur)

private theorem sequence_eq (p q : Prog) :
    IsaWitness.Forms.Impl.Prog.thenProg p q = p.thenProg q := by
  induction p <;> simp_all only [IsaWitness.Forms.Impl.Prog.thenProg, Prog.thenProg]

private theorem sample_run (s : State) :
    LdstKit.speSIMDFPTail.run s = .ok () (sampleEnd s) := by
  cases h : Register.SPESampleInFlight.get s.regs <;>
    simp only [LdstKit.speSIMDFPTail, Prog.run_test, h, Bool.false_eq_true, ↓reduceIte,
      Prog.run_setRegs, Prog.run_done, sampleEnd]

private theorem load_run (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize)
    (d : Fin 32) (va : BitVec 64) (a : AccessDescriptor) (s : State) :
    (IsaWitness.Forms.Impl.LdstKit.loadVector w d va a).run s =
      match (Mem.Call.read va w.bytes a).run s with
      | .ok v t => .ok () (loadEnd d v t)
      | .error e t => .error e t := by
  unfold IsaWitness.Forms.Impl.LdstKit.loadVector IsaWitness.Forms.Impl.LdstKit.loadVectorThen
  rw [Prog.run_call]
  simp only [Call.run, sequence_eq, Prog.thenProg_run]
  cases hm : (Mem.Call.read va w.bytes a).run s with
  | error => rfl
  | ok v t =>
    change ((SimdReg.writeV d (fun _ => v)).run >>= fun _ => LdstKit.speSIMDFPTail.run) t = _
    simp only [Bind.bind, EStateM.bind, write_run, sample_run, loadEnd]

/-- Every legal SIMD/FP LDUR reduces to one actual Sail memory read.
The error branch keeps its returned state. The success branch has no base writeback. -/
theorem ldur_step {real : Type} [SailReal real] (x : Fields) (pc : Int)
    (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize) {s : State}
    (hw : transferSize x.high x.size = some w)
    (hr : UserReady form s) (he : LoadEnabled form.seeIndex x.rn s) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      match loadRead w.bytes x.rn x.imm (seen form.seeIndex s)
          (readStart x.rn (seen form.seeIndex s)) with
      | .ok v t => .ok () (loadEnd (target x.rt) v t)
      | .error e t => .error e t := by
  refine (decode_body (d := data) (E := exec) rfl rfl step_simdfp_ldur
    (real := real) x pc hr he.1).trans ?_
  change (program x).run _ = _
  simp only [program, IsaWitness.Forms.Impl.Forms.SimdFpImmediate.immediateProg, hw]
  let k := fun a b => IsaWitness.Forms.Impl.LdstKit.loadVector w (target x.rt)
    (b + sign_extend x.imm 64) a
  exact (prefix_run x.rn (seen form.seeIndex s) he.2.1 he.2.2 k).trans
    (load_run w (target x.rt) (loadAddress x.rn x.imm (seen form.seeIndex s).regs)
      (loadDescriptor x.rn (seen form.seeIndex s)) (readStart x.rn (seen form.seeIndex s)))

/-- Reserved width encodings raise Undefined before the memory access. -/
theorem ldur_reserved {real : Type} [SailReal real] (x : Fields) (pc : Int) {s : State}
    (hw : transferSize x.high x.size = none) (hr : UserReady form s)
    (hb : featureAt s.regs .FEAT_BTI = true → btiFault (seen form.seeIndex s) = false) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      .error (.User (.Error_Undefined ())) (seen form.seeIndex s) := by
  refine (decode_body (d := data) (E := exec) rfl rfl step_simdfp_ldur
    (real := real) x pc hr hb).trans ?_
  change (program x).run _ = _
  simp only [program, IsaWitness.Forms.Impl.Forms.SimdFpImmediate.immediateProg, hw,
    Prog.run_raise]

end IsaWitness.Release.TwoRun.Simd
