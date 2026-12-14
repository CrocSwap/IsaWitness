#!/usr/bin/env python3
"""D937/D969 mechanical porter for BitLaneFold + VectorArithRev (3) + VectorArithCount (3) + VectorArithRbit (1)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

# 1. BitLaneFold.lean (shared pure BitVec helper from v10)
bitlane_body = mech_port_body(
    strip_ns(git_show("IsaWitness/Std/Kit/BitLaneFold.lean"), "namespace IsaWitness.Std.VectorLanes")
)
bitlane_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# Pure `BitVec` lane-fold helpers (mechanically ported from v10 `BitLaneFold`; D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.ModelIface.Decode.FormsStep.SimdKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold

variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem v10RangeFoldRun
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {{β : Type}} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : β → Nat → β)
    (h : ∀ i, i < n → ∀ acc s, body i acc s = .ok (.yield (step acc i)) s)
    (init : β) (s : State) :
    forIn (m := SailM) (RangeFold.bounds n) init body s =
      .ok ((List.range' 0 n).foldl step init) s :=
  rangeFold_run n body (fun i acc => step acc i) init s (fun i hi acc => h i hi acc s)

theorem v10RangeFoldRunN
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {{β : Type}} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : Nat → β → β)
    (h : ∀ i, i < n → ∀ acc s, body i acc s = .ok (.yield (step i acc)) s)
    (init : β) (s : State) :
    forIn (m := SailM) (RangeFold.bounds n) init body s =
      .ok ((List.range' 0 n).foldl (fun b i => step i b) init) s :=
  rangeFold_run n body step init s (fun i hi acc => h i hi acc s)

private theorem mem_boundsFrom {{first size : Nat}} {{i : Int}} :
    i ∈ RangeFold.boundsFrom first size ↔ (first : Int) ≤ i ∧ i < (first : Int) + size := by
  change (if (1 : Int) > 0 then (first : Int) ≤ i ∧ i ≤ (first : Int) + size - 1 else _) ∧
    (i - (first : Int)) % 1 = 0 ↔ _
  simp only [show (1 : Int) > 0 by decide, ↓reduceIte, Int.emod_one, and_true]
  omega

theorem v10RangeFoldFrom {{β : Type}} (first size : Nat)
    (body : Int → β → SailM (ForInStep β)) (step : Nat → β → β)
    (ok : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b s,
      body i b s = .ok (.yield (step i b)) s) (init : β) (s : State) :
    (forIn (m := SailM) (RangeFold.boundsFrom first size) init body) s =
      .ok ((List.range' first size).foldl (fun b i => step i b) init) s := by
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (b : β)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) %
        (RangeFold.boundsFrom first size).step = 0) :
      IntRange.forIn'.loop (RangeFold.boundsFrom first size)
        (fun i _ b => body i b) b start modular s =
        .ok ((List.range' start remaining).foldl (fun b i => step i b) b) s := by
    induction remaining generalizing start b with
    | zero =>
      have hn : ¬ (start : Int) ∈ RangeFold.boundsFrom first size := by
        rw [mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have hend : start < first + size := by omega
      have hm : (start : Int) ∈ RangeFold.boundsFrom first size :=
        mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
      simp only [bind, EStateM.bind, ok start hs hend, List.range'_succ, List.foldl_cons]
      have next : (start + 1 : Nat) + k = first + size := by omega
      exact ih (start + 1) (by omega) next (step start b) (by simp [RangeFold.boundsFrom])
  exact aux size first (Nat.le_refl first) rfl init (by simp [RangeFold.boundsFrom])

theorem fold_project {{α β γ : Type}} (xs : List γ) (proj : α → β)
    (stepA : α → γ → α) (stepB : β → γ → β)
    (comm : ∀ a x, proj (stepA a x) = stepB (proj a) x) (init : α) :
    proj (xs.foldl stepA init) = xs.foldl stepB (proj init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons, ih, comm]

{bitlane_body}

end IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
""")
open("IsaWitness/ModelIface/Decode/FormsStep/BitLaneFold.lean", "w").write(bitlane_mod)

# 2. VectorArithRev.lean (3 forms: Rev16, Rev32, Rev64)
rev_geom_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/RevGeometry/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
rev_geom = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/RevGeometry.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
rev_prog_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/RevProgram/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
rev_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/RevProgram.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))

REV_SPECS = [
    ("step_rev16", "rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev", 8, 42, 38, ".half", "1#1", "0#1"),
    ("step_rev32", "rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev", 8, 42, 39, ".word", "0#1", "1#1"),
    ("step_rev64", "rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev", 8, 42, 40, ".double", "0#1", "0#1"),
]

rev_forms = ["""
def revResult (kind : RevKind) (size : BitVec 2) (q : BitVec 1) (n : Fin 32) (r : Regs) :
    BitVec (dataSize (q == 1#1)) :=
  match RevLayout.fromEncoding kind (q == 1#1) size with
  | none => 0
  | some g => revValue g n r

def revProg (kind : RevKind) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if (RevLayout.fromEncoding kind (q == 1#1) size).isSome then
    VectorResult.prog [4737, 4738] d (revResult kind size q n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def revModelFor (kind : RevKind) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match RevLayout.fromEncoding kind (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => revModel g d n

private theorem revModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (kind : RevKind) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    revModelFor kind size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (revProg kind size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : RevLayout.fromEncoding kind (q == 1#1) size with
  | none => simp only [revModelFor, revProg, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
  | some g =>
    simp only [revModelFor, revProg, h, Option.isSome_some, ↓reduceIte]
    have hval : revResult kind size q n = revValue g n := by funext r; simp only [revResult, h]
    rw [hval]
    exact hVR.result_run (dataSize_legal _) (revModel_run g d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)
"""]

for thm, ctor, seg, seg_len, arm, kind, op_bit, u_bit in REV_SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    rev_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (revProg {kind} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (revModelFor_run ready {kind} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = {op_bit} := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      revModelFor, RevLayout.fromEncoding, revModel, RevLayout.containers,
      RevLayout.group, RevLayout.bits, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

rev_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` REV16/REV32/REV64 (3 forms, mechanically ported; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithRev

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal

{rev_geom_defs}

{rev_geom}

{rev_prog_defs}

{rev_prog}

{"".join(rev_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithRev
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithRev.lean", "w").write(rev_mod)

# 3. VectorArithCount.lean (3 forms: Cls, Clz, Cnt)
cnt_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/CountProgram/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
cnt_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/CountProgram.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))

CNT_SPECS = [
    ("step_cls", "cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz", 1, 41, 0, ".sign", "0#1"),
    ("step_clz", "clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz", 1, 41, 1, ".zero", "1#1"),
    ("step_cnt", "cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt", 1, 41, 24, ".set", None),
]

cnt_forms = ["""
def countShape (mode : CountMode) (wide : Bool) (size : BitVec 2) : Option (Shape (dataSize wide)) :=
  match mode with
  | .set => if size == 0#2 then some (.vector (.byte wide)) else none
  | .sign | .zero =>
    if size == 3#2 then none else Option.map Shape.vector (Layout.fromEncoding size wide)

def countResult (mode : CountMode) (size : BitVec 2) (q : BitVec 1) (n : Fin 32) (r : Regs) :
    BitVec (dataSize (q == 1#1)) :=
  match countShape mode (q == 1#1) size with
  | none => 0
  | some g => countValue g mode n r

def countProg (mode : CountMode) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if (countShape mode (q == 1#1) size).isSome then
    VectorResult.prog [mode.seedSite, mode.counterSite] d (countResult mode size q n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def countModelFor (mode : CountMode) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match countShape mode (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => countModel g mode d n

private theorem countModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (mode : CountMode) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    countModelFor mode size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (countProg mode size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : countShape mode (q == 1#1) size with
  | none => simp only [countModelFor, countProg, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
  | some g =>
    simp only [countModelFor, countProg, h, Option.isSome_some, ↓reduceIte]
    have hval : countResult mode size q n = countValue g mode n := by funext r; simp only [countResult, h]
    rw [hval]
    exact hVR.result_run g.legal (countModel_run g mode d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)
"""]

for thm, ctor, seg, seg_len, arm, mode, u_bit in CNT_SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    if u_bit is not None:
        u_line = f"  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)\n"
        c_args = "(fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)"
        rw_args = "hrd, hrn, hsz, hu, hq"
    else:
        u_line = ""
        c_args = "(fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1)"
        rw_args = "hrd, hrn, hsz, hq"
    cnt_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (countProg {mode} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (countModelFor_run ready {mode} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
{u_line}  change {dec_fn}
    {c_args} _ = _
  rw [{rw_args}]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      countModelFor, countShape, countModel, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Layout.pairs, Shape.bits, Shape.lanes, dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

cnt_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` CLS/CLZ/CNT (3 forms, mechanically ported; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.CountOp
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCount

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

{cnt_defs}

{cnt_prog}

{"".join(cnt_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCount
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithCount.lean", "w").write(cnt_mod)
print("Generated BitLaneFold, VectorArithRev (3 forms), VectorArithCount (3 forms)")
