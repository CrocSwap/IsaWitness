# Adding a New Instruction Form (`Forms.Open.step` & `Forms` Tables, D937)

This guide explains how to add a new AArch64 instruction form to the `IsaWitness` rewrite without
writing a hand-crafted per-form decode/step proof.

## Architecture Overview

1. **Form catalog & specification (`IsaWitness.Base` / `IsaWitness.Forms`)**:
   - Each form has one constructor in `IsaWitness/Base/Interface/Form.lean` (`mask`, `value`,
     `seeIndex`, name) and one `FormData` record under `IsaWitness/Forms/<Family>/Data.lean` (or
     per-form data module), registered in `IsaWitness/Forms/Table/Data.lean`.
   - Side-condition tables (`Raises`, `Draws`, `Reads`, `Writes`, `Calls`, `Choices`, `CallArgs`,
     `ViewQuiet`, `FramesOk`) are generated from `Forms.Table.Data` by the scripts in
     `tools/forms/ct1gen/`.

2. **Certified decode routing + family execution (`IsaWitness.ModelIface.Decode.FormsStep`)**:
   - `IsaWitness.Forms` is a non-model namespace and cannot import `ArmFull`. Therefore
     `FormData.Step` equations live in `IsaWitness.ModelIface.Decode.FormsStep.<Family>` and are
     re-exported through `IsaWitness.ModelIface.Decode.Export.FormsStepSimd` (SIMD/FP, 409 forms)
     and the integer/system counterpart.
   - Routing uses the existing certified segment decoders (`SimdSegments.decodeCertified` /
     `LdstSegments.decodeCertified` / etc.):
     - **Plain forms (747 / 774 = 96.5%)**: `excluded = []`; routing closes automatically by
       `decide +kernel` against the form's `(mask, value, seeIndex)` from `Form.lean`.
     - **Reserved/shadowed forms (27 / 774 = 3.5%)**: pass the exact earlier-clause `Guard` (one
       per-family predicate, e.g., `bicImmGuard` for `Movi`) to `decodeCertifiedWith`.
   - Execution uses one shared per-family kernel theorem (e.g., `VectorArithCompareKernel`,
     `VectorArithWrap`, `VectorLogical`, `VectorPermute`) parameterized by the form's layout/op
     flags. No hand-written per-form execution proof is needed.

3. **Release wiring (`IsaWitness.Release`)**:
   - `Release` imports `Forms.Export` and `ModelIface.Decode.Export.FormsStep*`. Each form's
     `FormData.Step` field is closed by definitional equality (`exact step_<form> ...`) with zero
     duplicate `Prog` definitions and zero `Binding` files.

## Step-by-Step: Adding a New Form

### 1. What to Edit
1. **Form catalog row**: Ensure the form's constructor exists in
   `IsaWitness/Base/Interface/Form.lean` with its `(mask, value, seeIndex)` and its `FormData` is
   registered in `IsaWitness/Forms/<Family>/` and `IsaWitness/Forms/Table/Data.lean`.
2. **Family step table row**: Add one entry to the `SPECS` list in the owning generator under
   `tools/forms/ct1gen/` (e.g., `gen_va_compare.py`, `gen_va_compare_zero.py`, or the unified
   `gen_step_simd.py`):
   - `(theorem_name, form_ctor, segment_idx, arm_idx, family_params...)`.
   - Only if the form is shadowed by an earlier decode arm in its segment, reference (or add) the
     family's `Guard` predicate.
3. **Export list**: Add `step_<form>` to `IsaWitness/ModelIface/Decode/Export/FormsStepSimd.lean`
   (or regenerate it from the generator).

### 2. What Is Generated
Running the generators produces:
- `IsaWitness/ModelIface/Decode/FormsStep/<Family>.lean` — certified routing + family-kernel
  instantiation for every form in the family's `SPECS` table.
- `IsaWitness/Forms/<Family>/{Raises,Draws,Reads,Writes,Calls,Choices}.lean` and
  `IsaWitness/Forms/Table/*.lean` — per-form property proofs and table dispatches.

### 3. What to Run
From the worktree root:

```bash
# 1. Regenerate the FormsStep module for your family
python3 tools/forms/ct1gen/gen_va_compare.py          # (or the target family generator)

# 2. Regenerate Forms property tables if you added a new Forms.Table.Data row
python3 tools/forms/ct1gen/gen_export.py

# 3. Compile the generated module(s) and Export facade (use your assigned cores)
python3 ~/fleet/sprint/rewrite/ct1/kitqual.py 10 \
  IsaWitness.ModelIface.Decode.FormsStep.<Family> \
  IsaWitness.ModelIface.Decode.Export.FormsStepSimd

# 4. Run the static land gate (must print ADMITTED; checks C1-C10 including <=100 cols)
timeout 100 python3 /tmp/ct1_chk/tools/checks/rwcheck.py static . HEAD rewrite
```

### Verification Checklist
- `rwcheck.py static` reports `ADMITTED` (0 C6 >100-col violations, 0 forbidden imports, 0 `sorry`).
- Each generated `FormsStep.<Family>` module compiles in `< 40s` CPU on a single core.
- The `step_<form>` theorem matches `FormData.Step` by definitional equality in `Release`.
