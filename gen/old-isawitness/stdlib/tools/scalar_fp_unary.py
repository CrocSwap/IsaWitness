# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Shared decoder geometry and pre-EndOfDecode choice proof for scalar unary forms."""

import re
from gen_reg_data import Field, ROOT, encoding, inventory
from simd_route_binding import adapter


def unary_binding(form):
    mask, value, see = inventory(form)
    decoder = f"decode_{form}"
    fields = (Field("rd", 0, 5), Field("rn", 5, 5), Field("ftype", 22, 2))
    encoded = encoding(form, mask, value, fields)
    bound = adapter(form, ((0, 5, "rd"), (5, 5, "rn"), (15, 2, None), (22, 2, "ftype")), real_decoder=True)
    source = (ROOT / ".model/ArmFull/Fn/M1204.lean").read_text()
    raw = source.split(f"def {decoder} ", 1)[1].split("\ndef ", 1)[0]
    site = int(re.search(r"undefined_FPUnaryOp \(← occLabel (\d+)\)", raw)[1])
    return encoded, bound, decoder, see, site, (value >> 15) & 3


def decoder_proof(decoder, see, operation, *, real_program=False):
    carrier = "real " if real_program else ""
    equality = "Sign.RealEndOfDecode.DecodeEq form encode body" if real_program else "EodCases.DecodeEq form encode body []"
    unfolding = "execute, Sign.execute" if real_program else "execute"
    return f"""private theorem decode_run (real : Type) [SailReal real] (bti : Bool) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} (real := real) x.rd x.rn {operation}#2 x.ftype s = (body {carrier}bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨ftype, rn, rd⟩
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp : featureAt s.regs .FEAT_FP16 <;>
      simp (config := {{decide := true}}) only [body, Format.select, testRegs, Prog.run_test,
        hp, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ hb cfg] | rw [invalid_run _ _ hb cfg]
  all_goals
    unfold {decoder}
    simp (config := {{decide := true}}) only [{unfolding}, dst, src, Format.bits, nat, HaveFP16Ext, feature_run,
      hp, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState, bind,
      EStateM.bind, PreSail.occLabel, undefined_FPUnaryOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get,
      getThe, MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () s <;> rfl

theorem decode_eq : {equality} := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
  exact decode_run real bti x _ hb (ReadyBtiStep.preparedConfig ready {see} [])
"""

