#!/usr/bin/env python3
"""Generate concrete FormSpec + StepTheorem modules for all 30 single-register LSE Atomic forms."""
import os, re
from pathlib import Path

from module_header import module_renderer

lean_module_source = module_renderer(
    "prog_reads",
)

ROOT = Path(__file__).resolve().parents[1]
INV = open(f"{ROOT}/IsaWitness/Std/Inventory.lean").read()

SEGS = {}
for i in range(9):
    txt = open(f"{ROOT}/IsaWitness/Std/Decode/LdstSegments/S0{i}.lean").read()
    rb = txt[txt.find("def routes"):txt.find("noncomputable def actions")]
    SEGS[i] = [int(m) for m in re.findall(r",\s*(\d+)⟩", rb)]

def locate(form):
    vals = re.findall(rf"«{form}» => (0x[0-9A-Fa-f]+)#32", INV)
    see = int(re.search(rf"«{form}» => (\d+)\b", INV).group(1))
    for i, sees in SEGS.items():
        if see in sees:
            return i, sees.index(see), len(sees), see, vals[0], vals[1]
    raise RuntimeError(f"not found: {form}")

# (ModName, form_name, kind, op_ctor_or_None, opc_val_or_None, fixed_dsz_or_None)
FORMS = [
    ("CAS",     "cas_aarch64_instrs_memory_atomicops_cas_single",  "cas", None, None, None),
    ("CASB",    "casb_aarch64_instrs_memory_atomicops_cas_single", "cas", None, None, 8),
    ("CASH",    "cash_aarch64_instrs_memory_atomicops_cas_single", "cas", None, None, 16),
    ("SWP",     "swp_aarch64_instrs_memory_atomicops_swp",         "swp", None, None, None),
    ("SWPB",    "swpb_aarch64_instrs_memory_atomicops_swp",        "swp", None, None, 8),
    ("SWPH",    "swph_aarch64_instrs_memory_atomicops_swp",        "swp", None, None, 16),
]

LD_OPS = [
    ("LDADD",  "ldadd",  "AtomicOp.add.toMem",  0),
    ("LDCLR",  "ldclr",  "AtomicOp.clr.toMem",  1),
    ("LDEOR",  "ldeor",  "AtomicOp.eor.toMem",  2),
    ("LDSET",  "ldset",  "AtomicOp.set.toMem",  3),
    ("LDSMAX", "ldsmax", "AtomicOp.smax.toMem", 4),
    ("LDSMIN", "ldsmin", "AtomicOp.smin.toMem", 5),
    ("LDUMAX", "ldumax", "AtomicOp.umax.toMem", 6),
    ("LDUMIN", "ldumin", "AtomicOp.umin.toMem", 7),
]
for idx, (MOD, low, op_ctor, opc_val) in enumerate(LD_OPS):
    base_site = 4368 + 3 * idx
    FORMS.append((MOD,       f"{low}_aarch64_instrs_memory_atomicops_ld",  "ld", op_ctor, (opc_val, base_site), None))
    FORMS.append((f"{MOD}B", f"{low}b_aarch64_instrs_memory_atomicops_ld", "ld", op_ctor, (opc_val, base_site + 1), 8))
    FORMS.append((f"{MOD}H", f"{low}h_aarch64_instrs_memory_atomicops_ld", "ld", op_ctor, (opc_val, base_site + 2), 16))

OUT_DIR = f"{ROOT}/IsaWitness/Std/Forms/LoadStore/Atomic"
os.makedirs(OUT_DIR, exist_ok=True)

def field_lemma(name, lo, width):
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = x.{name} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega"""

for mod, form_name, kind, op_ctor, opc_val, fixed_dsz in FORMS:
    seg, arm_idx, seg_len, see, mask_hex, val_hex = locate(form_name)
    val_int = int(val_hex, 16)
    decode_fn = f"decode_{form_name}"
    has_sf = (fixed_dsz is None)

    if kind == "cas":
        # mask: 0xBFA07C00 (sf at 30) or 0xFFA07C00 (fixed size)
        # bits: 31..23 (9b or 1+1+7), 22=L, 21=1, 20..16=Rs, 15=o0, 14..10=31#5, 9..5=Rn, 4..0=Rt
        if has_sf:
            bit31 = (val_int >> 31) & 1
            mid7 = (val_int >> 23) & 0x7F
            fields = [("sf", 30, 1), ("L", 22, 1), ("Rs", 16, 5), ("o0", 15, 1), ("Rn", 5, 5), ("Rt", 0, 5)]
            encode_def = f"def encode (x : Fields) : BitVec 32 := {bit31}#1 +++ x.sf +++ {mid7}#7 +++ x.L +++ 1#1 +++ x.Rs +++ x.o0 +++ 31#5 +++ x.Rn +++ x.Rt"
            size_simp = f"""  have h_size : (encode x).extractLsb' 30 2 = {bit31}#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega"""
        else:
            hi9 = (val_int >> 23) & 0x1FF
            size2 = (val_int >> 30) & 3
            fields = [("L", 22, 1), ("Rs", 16, 5), ("o0", 15, 1), ("Rn", 5, 5), ("Rt", 0, 5)]
            encode_def = f"def encode (x : Fields) : BitVec 32 := {hi9}#9 +++ x.L +++ 1#1 +++ x.Rs +++ x.o0 +++ 31#5 +++ x.Rn +++ x.Rt"
            size_simp = f"  have h_size : (encode x).extractLsb' 30 2 = {size2}#2 := sliceOfMask (lo := 30) (len := 2) pinned (by decide)"
    else:
        # swp / ld: mask 0xBF20FC00 (sf at 30) or 0xFF20FC00 (fixed size)
        # bits: 31..24 (8b or 1+1+6), 23=A, 22=R, 21=1, 20..16=Rs, 15..10=6b fixed, 9..5=Rn, 4..0=Rt
        low6 = (val_int >> 10) & 0x3F
        if has_sf:
            bit31 = (val_int >> 31) & 1
            mid6 = (val_int >> 24) & 0x3F
            fields = [("sf", 30, 1), ("A", 23, 1), ("R", 22, 1), ("Rs", 16, 5), ("Rn", 5, 5), ("Rt", 0, 5)]
            encode_def = f"def encode (x : Fields) : BitVec 32 := {bit31}#1 +++ x.sf +++ {mid6}#6 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++ {low6}#6 +++ x.Rn +++ x.Rt"
            size_simp = f"""  have h_size : (encode x).extractLsb' 30 2 = {bit31}#1 +++ x.sf := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega"""
        else:
            hi8 = (val_int >> 24) & 0xFF
            size2 = (val_int >> 30) & 3
            fields = [("A", 23, 1), ("R", 22, 1), ("Rs", 16, 5), ("Rn", 5, 5), ("Rt", 0, 5)]
            encode_def = f"def encode (x : Fields) : BitVec 32 := {hi8}#8 +++ x.A +++ x.R +++ 1#1 +++ x.Rs +++ {low6}#6 +++ x.Rn +++ x.Rt"
            size_simp = f"  have h_size : (encode x).extractLsb' 30 2 = {size2}#2 := sliceOfMask (lo := 30) (len := 2) pinned (by decide)"

    fields_decl = "structure Fields where\n" + "\n".join(f"  {n} : BitVec {w}" for n, _, w in fields)
    field_lemmas = "\n\n".join(field_lemma(n, lo, w) for n, lo, w in fields)
    inj_lines = "\n".join(f"  have h_{n} := field_{n} x; rw [h, field_{n}] at h_{n}" for n, _, _ in fields)
    onto_wit = "⟨" + ", ".join(f"word.extractLsb' {lo} {w}" for _, lo, w in fields) + "⟩"
    dsz_fn = "def dsz (x : Fields) : Nat := if x.sf = 1#1 then 64 else 32" if has_sf else ""

    if kind == "cas":
        if has_sf:
            raw_body = "noncomputable def rawBody (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_atomicops_cas_single (x.L == 1#1) (dsz x) x.Rn.toNat (dsz x) (x.o0 == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)"
            prog_def = "def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (casSingleProg (x.L == 1#1) (x.o0 == 1#1) (dsz x) (dsz x) x.Rn x.Rs x.Rt)"
            exec_inner = """  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [rawBody, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact casSingle_run (x.L == 1#1) (x.o0 == 1#1) 32 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [rawBody, dsz, h1, ↓reduceIte]
    exact casSingle_run (x.L == 1#1) (x.o0 == 1#1) 64 64 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm"""
            dec_cases = f"""  · simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    rcases hsf : x.sf.toNat with _ | _
    · have h0 : x.sf = 0#1 := by bv_omega
      simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl
    · have h1 : x.sf = 1#1 := by bv_omega
      simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl"""
        else:
            raw_body = f"noncomputable def rawBody (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_atomicops_cas_single (x.L == 1#1) {fixed_dsz} x.Rn.toNat 32 (x.o0 == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)"
            prog_def = f"def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (casSingleProg (x.L == 1#1) (x.o0 == 1#1) {fixed_dsz} 32 x.Rn x.Rs x.Rt)"
            exec_inner = f"  exact casSingle_run (x.L == 1#1) (x.o0 == 1#1) {fixed_dsz} 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm"
            dec_cases = f"""  · simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, rawBody, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl"""

        body_section = f"""{raw_body}

noncomputable def body (x : Fields) : SailM Unit :=
  FeatureGate.guard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

{prog_def}

def execSpec : ExecSpec Fields where
  prog := prog
  reads := ldstReads
  prog_reads := fun x => featGuardProg_reads .FEAT_LSE (casSingleProg_reads _ _ _ _ x.Rn x.Rs x.Rt)
  bti_reads := btiReads_sub_ldstReads

private theorem decode_eq : RangedBtiStep.DecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by change {seg} < 9; decide
  let arm := List.get segments[{seg}] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog {seg} {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (BtiStep.ready_see form s ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
{size_simp}
  change {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 15 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_o0, field_Rs, field_L, h_size]
  let st := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decode_fn} _ _ _ _ _ _ st = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← FeatureGate.move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
{dec_cases}

private theorem exec_eq : ExecEqM body execSpec := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
{exec_inner}

noncomputable def spec : FormSpec form :=
  BtiStep.spec execSpec [] encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  MemFeatureGate.spec_step decode_eq exec_eq"""

    elif kind == "swp":
        if has_sf:
            raw_body = "noncomputable def rawBody (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_atomicops_swp ((x.A == 1#1) && (x.Rt != 31#5)) (dsz x) x.Rn.toNat (dsz x) (x.R == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)"
            prog_def = "def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (swpSingleProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (dsz x) (dsz x) x.Rn x.Rs x.Rt)"
            exec_inner = """  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    simp only [rawBody, dsz, h0, reduceCtorEq, ↓reduceIte]
    exact swpSingle_run _ _ 32 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm
  · have h1 : x.sf = 1#1 := by bv_omega
    simp only [rawBody, dsz, h1, ↓reduceIte]
    exact swpSingle_run _ _ 64 64 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm"""
            dec_cases = f"""  · simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    rcases hsf : x.sf.toNat with _ | _
    · have h0 : x.sf = 0#1 := by bv_omega
      simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl
    · have h1 : x.sf = 1#1 := by bv_omega
      simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, rawBody, dsz, h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl"""
        else:
            raw_body = f"noncomputable def rawBody (x : Fields) : SailM Unit :=\n  execute_aarch64_instrs_memory_atomicops_swp ((x.A == 1#1) && (x.Rt != 31#5)) {fixed_dsz} x.Rn.toNat 32 (x.R == 1#1) x.Rs.toNat x.Rt.toNat (x.Rn.toNat != 31)"
            prog_def = f"def prog (x : Fields) : Prog := featGuardProg .FEAT_LSE (swpSingleProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) {fixed_dsz} 32 x.Rn x.Rs x.Rt)"
            exec_inner = f"  exact swpSingle_run _ _ {fixed_dsz} 32 (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt s hm"
            dec_cases = f"""  · simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h31 := int_bne31 x.Rn.toNat
    simp only [{decode_fn}, HaveAtomicExt, feature_run, bind, EStateM.bind, hf, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, rawBody, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]; rfl"""

        body_section = f"""{raw_body}

noncomputable def body (x : Fields) : SailM Unit :=
  FeatureGate.guard .FEAT_LSE (rawBody x) (sailThrow (.Error_Undefined ()))

{prog_def}

def execSpec : ExecSpec Fields where
  prog := prog
  reads := ldstReads
  prog_reads := fun x => featGuardProg_reads .FEAT_LSE (swpSingleProg_reads _ _ _ _ x.Rn x.Rs x.Rt)
  bti_reads := btiReads_sub_ldstReads

private theorem decode_eq : RangedBtiStep.DecodeEq encode body form [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by change {seg} < 9; decide
  let arm := List.get segments[{seg}] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog {seg} {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (BtiStep.ready_see form s ready)) certificate winner
  rw [exactCall]
  simp only [bumpsState, List.foldl]
{size_simp}
  change {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_Rs, field_R, field_A, h_size]
  let st := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decode_fn} _ _ _ _ _ _ st = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) st
  unfold body
  rw [← FeatureGate.move_after_end .FEAT_LSE st _ _ ready.aarch64 ready.aa64el0]
  cases hf : featureAt st.regs .FEAT_LSE
{dec_cases}

private theorem exec_eq : ExecEqM body execSpec := by
  intro x s hm
  refine featGuard_run .FEAT_LSE (rawBody x) _ s ?_
{exec_inner}

noncomputable def spec : FormSpec form :=
  BtiStep.spec execSpec [] encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  MemFeatureGate.spec_step decode_eq exec_eq"""

    else:
        opc_val, ld_site = opc_val
        # kind == "ld" (all 24 LDADD*..LDUMIN*, using EodCases.spec + lseBumpEod_run for site {ld_site}!)
        if has_sf:
            prog_def = f"def prog (bti : Bool) (x : Fields) : Prog :=\n  lseBumpEodProg bti {ld_site} (atomicLdProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5) {op_ctor} (dsz x) (dsz x) x.Rn x.Rs x.Rt)"
            exec_step = f"""  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady (bumpState {ld_site} st) := memReady_decode form.seeIndex [{ld_site}] (memReady_of ready)
  rcases hsf : x.sf.toNat with _ | _
  · have h0 : x.sf = 0#1 := by bv_omega
    have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5) {op_ctor} 32 32
      (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState {ld_site} st) hmr
    have hlse := lseBumpEod_run b {ld_site} (do undefined_MemAtomicOp (← occLabel {ld_site}) ()) _ _ st hb ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
    simp only [{decode_fn}, prog, dsz, h0, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
    exact hlse
  · have h1 : x.sf = 1#1 := by bv_omega
    have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5) {op_ctor} 64 64
      (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState {ld_site} st) hmr
    have hlse := lseBumpEod_run b {ld_site} (do undefined_MemAtomicOp (← occLabel {ld_site}) ()) _ _ st hb ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
    simp only [{decode_fn}, prog, dsz, h1, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
    exact hlse"""
        else:
            prog_def = f"def prog (bti : Bool) (x : Fields) : Prog :=\n  lseBumpEodProg bti {ld_site} (atomicLdProg ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5) {op_ctor} {fixed_dsz} 32 x.Rn x.Rs x.Rt)"
            exec_step = f"""  have h31 := int_bne31 x.Rn.toNat
  have hmr : MemReady (bumpState {ld_site} st) := memReady_decode form.seeIndex [{ld_site}] (memReady_of ready)
  have hbody := atomicLd_run ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5) {op_ctor} {fixed_dsz} 32
    (by decide) (by decide) (by decide) x.Rn x.Rs x.Rt (bumpState {ld_site} st) hmr
  have hlse := lseBumpEod_run b {ld_site} (do undefined_MemAtomicOp (← occLabel {ld_site}) ()) _ _ st hb ready.aarch64 ready.aa64el0 ⟨_, rfl⟩ hbody
  simp only [{decode_fn}, prog, h31, Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte]
  exact hlse"""

        body_section = f"""{prog_def}

private theorem prog_reads (bti : Bool) (x : Fields) : (prog bti x).Reads ldstReads :=
  lseBumpEodProg_reads bti {ld_site} (atomicLdProg_reads _ _ _ _ _ _ x.Rn x.Rs x.Rt)

private theorem decode_eq : EodCases.DecodeEq form encode prog [] := by
  intro b real _ x pc s ready hb
  have pinned : encode x &&& {mask_hex}#32 = {val_hex}#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by change {seg} < 9; decide
  let arm := List.get segments[{seg}] ⟨{arm_idx}, by change {arm_idx} < {seg_len}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := rfl
  have certificate : certifiedSegment catalog {seg} {mask_hex}#32 {val_hex}#32 none {see} = true := by decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (ldstTopOfMask pinned (by decide) (by decide)) lower (of_decide_eq_true (BtiStep.ready_see form s ready)) certificate winner
  rw [exactCall]
{size_simp}
  have h_opc : (encode x).extractLsb' 12 3 = {opc_val}#3 := sliceOfMask (lo := 12) (len := 3) pinned (by decide)
  change {decode_fn} (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 3) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 2) _ = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, h_opc, field_Rs, field_R, field_A, h_size]
  let st := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decode_fn} _ _ _ _ _ _ _ st = (prog b x).run st
{exec_step}

noncomputable def spec : FormSpec form :=
  EodCases.spec prog [] ldstReads prog_reads encode encode_mask encode_inj encode_onto (by decide) rfl

theorem step : StepTheorem spec :=
  EodCases.spec_step decode_eq"""

    code = f"""/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.MemFeatureGate

/-! `{mod}` (`{form_name}`): FormSpec and StepTheorem. Generated by `tools/gen_ldst_atomic.py`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstRouting
open IsaWitness.Std.Decode.LdstSegments IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.MemFeatureGate
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.LoadStore.Atomic.{mod}

abbrev form : Form := .«{form_name}»

{fields_decl}

{encode_def}

{field_lemmas}

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& {mask_hex}#32 = {val_hex}#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
{inj_lines}
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value)
    (_ : ∀ c ∈ form.reserved, word &&& c.1 ≠ c.2) : ∃ x, encode x = word := by
  refine ⟨{onto_wit}, ?_⟩
  replace h : word &&& {mask_hex}#32 = {val_hex}#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega

{dsz_fn}

{body_section}

#print axioms step

end IsaWitness.Std.Forms.LoadStore.Atomic.{mod}
"""
    open(f"{OUT_DIR}/{mod}.lean", "w").write(lean_module_source(code))
print(f"Generated {len(FORMS)} LSE Atomic forms")
