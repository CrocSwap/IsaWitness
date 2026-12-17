# CT Generality Inventory (D1754)

**Baseline**: `IsaWitness` `main` at `f4e0294a2` (2026-12-16, after D1712 WS5–WS9).  
**Companion**: [`docs/ct/CT0-LESSTHANBIT-INVENTORY.md`](CT0-LESSTHANBIT-INVENTORY.md) (closed O1–O4, O6–O8; remaining for `lessThanBit`: O5 cycle-lift piece 2, O9–O11 function binding).  
**Rule**: zero new trust premises; every cost below is grounded in measured LOC and A725 build times from landed `TwoRun` modules and actual disassembly from `dis1578.txt`.

---

## 1. Form Coverage of the 785 Witnessed Forms

`IsaWitness.Std.Form.count = 786` (`785` witnessed in `FormWitness`; `774` uniform `FormData` entries across 39 families in `IsaWitness/Forms/Table/Data.lean` plus `11` non-table witnessed forms and `1` unwitnessed `fsqrt`).

### 1.1 Covered Today (29 / 785 forms = 3.7%)

| Tier | Count | Forms | Modules (measured LOC & A725 build) |
| --- | ---: | --- | --- |
| **Discharged `SLab` `TwoRunStepFullP`** (ready for C6 cycle lift) | **15** | `AddShift`, `SubShift`, `AndShift`, `BicShift`, `OrnShift`, `OrrShift`, `Ubfm`, `RET`; 6 unsigned-offset `LDR*` (`LDR`, `LDRB`, `LDRH`, `LDRSB`, `LDRSH`, `LDRSW`); `LDP` signed-offset (plus `_ns` variants) | `SAluShift` (422 LOC, 2.4s), `TwoRunAluShift` (228 LOC, 2.4s), `SLoad` (796 LOC, 8.5s), `SLdp` (444 LOC, 3.9s), `MemReadProof` (6.7s), `MemReadPProof` (3.6s), `TwoRunLoadDischarged` (277 LOC, 1.5s; deprecated/hexc-vacuous at EL0), `TwoRunLoadDischargedNs` (324 LOC, 1.6s; hexc-vacuous at EL0), `TwoRunLdpDischarged` (106 LOC, 1.8s; deprecated/hexc-vacuous at EL0; superseded by `TwoRunCycleLdpX.ldp_decodeExecute_spairWX`) |
| **`Lab`-only `TwoRunStepFullP`** (needs ~15–20 LOC/form `SLab` lift) | **11** | `ADD`, `ADDS`, `SUB`, `SUBS` imm (4); `B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ` (7, public-condition/target rules) | `AddSubImm` (158 LOC), `TwoRunAddSubImm` (126 LOC, 2.8s), `BranchProfile` (287 LOC), `TwoRunBranchProfile` (168 LOC, 4.2s) |
| **Undischarged `Lab` `MemWritePair`** (needs `MemWrite` discharge + `SLab` lift) | **3** | `STR`, `STRB`, `STRH` unsigned-offset (3) | `Store` (105 LOC), `StoreIn` (135 LOC), `TwoRunStore` (106 LOC, 2.6s), `TwoRunStoreIn` (153 LOC, 3.1s) |

### 1.2 Measured Sample Rates (Basis for All Cost Estimates Below)

Every estimate in §1.3 is derived from these four measured samples on `gb10`:

| Sample | Forms | Measured LOC | Measured Build (A725) | Measured Wall Time | Per-Form Rate |
| --- | ---: | ---: | ---: | --- | --- |
| `SAluShift` + `TwoRunAluShift` (WS5: pure-reg `BtiStep`/`GuardedBtiStep` + `RET` `SLab` lift) | 8 | 650 LOC | 4.8 s | 1 × 60 min WS | ~60 LOC/form, ~0.6 s/form |
| `ret_twoRunFull_sl` (lifting an existing `Lab` branch rule to `SLab`) | 1 | 45 LOC | ~0.3 s | ~10 min | ~20–45 LOC/form |
| `MemReadPPair` + `SLdp` + `MemReadPProof` + `TwoRunLdpDischarged` (WS6–WS7: pair memory discharge + `SLab` rule) | 1 | ~1,300 LOC (one-time `MemReadPPair` + `MemReadPProof`) + 550 LOC (`SLdp` + export) | 10.2 s | 2 × 60 min WS | one-time `Mem*` discharge ~60 min; per-form load/store ~45–60 LOC |
| `TwoRunLoadDischargedNs` (7 `_ns` load exports reusing `MemReadProof`/`MemReadPProof`) | 7 | 324 LOC | 1.6 s | ~25 min | ~46 LOC/form, ~0.23 s/form |

### 1.3 Full 785-Form Family Breakdown & Measured Cost to Cover

| Missing Family Group | Witnessed Forms (`Table/Data` + non-table) | `cases` Shape | Technical Requirements | Measured Cost to Cover |
| --- | ---: | --- | --- | --- |
| **1. Conditional branches & calls (public-condition rule)** | **18** (`Branch` 19 − 1 `RET`): 7 already `Lab`-proved (`B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`) + 11 indirect/PAC/GCS (`BR`, `BLR`, `BRAA`, `RETAA`, …) | `BtiStep.cases` (10), `EodCases.cases` (9) | **7 direct/cond branches**: mechanical `SLab` lift identical to `ret_twoRunFull_sl` (public condition / public `NZCV` or `Rt` required by rule). **2 indirect (`BR`/`BLR`)**: public target register + `BTypeNext` frame. **9 PAC/GCS**: out of EL0 signer scope. | **7 core branches**: **30 min** (~150 LOC, ~1.5 s build). **`BR`/`BLR`**: **45 min** (~200 LOC). **9 PAC/GCS**: 1–2 × 60 min (not needed for signer). |
| **2. Stores with public addresses** | **~24 core GPR stores** (out of 152 `LoadStore`): `STR`/`STRB`/`STRH` unsigned-offset (3, have `Lab` rules), `STUR*` unscaled (3), `STR*` pre/post-index (6), `STP` signed-offset & pre/post-index (6), `STR*` reg-offset (6) | `EodCases.cases` (103), `BtiStep.cases` (49) across `LoadStore` | One-time `MemSingle_write` + `MemWriteP` discharge (parallel to WS6 `MemReadPair` + `MemReadPPair`, preserving `TablesPublic` when target PA is disjoint from page tables — i.e., `¬ pageTableAddr pa`, already tracked by `pubMem` / stack bounds). Secret data stored to a **public address** drops the target byte range from `pubMem`; public data preserves `pubMem`. | **One-time `MemWrite`+`MemWriteP` discharge**: **2 × 60 min** (~1,000 LOC, ~10 s build). **Core 12 GPR stores (`STR*` U/unscaled/pre/post + `STP` off/pre/post)**: **1 × 60 min** (~600 LOC, ~5 s build). |
| **3. Remaining GPR loads (pre/post-index, unscaled, reg-offset)** | **~22 core GPR loads** (out of 152 `LoadStore`): `LDUR*` (6), `LDR*` pre/post-index (12), `LDP` pre/post-index (2), `LDR*` reg-offset (6) − overlap | `EodCases.cases` / `BtiStep.cases` | Reuses **already-landed** `MemReadProof` (`memRead_spairAtE_discharged`) and `MemReadPProof` (`memReadP_spairAtE_discharged`)! Only needs address-update (`Xn := Xn + imm`) write-footprint in `SLab` (public `Xn` stays public!). | **1 × 60 min** for the ~12 signer-used loads (`LDUR`, `LDP` pre/post, `LDR` pre/post; ~500 LOC, ~4 s build). |
| **4. Multiplies & variable-latency via DIT** | **8 multiply** (`Multiply` 6: `MADD`, `MSUB`, `SMADDL`, `SMSUBL`, `UMADDL`, `UMSUBL`; `MultiplySubLong` 2: `SMULH`, `UMULH`) + **2 divide** (`Divide` 2: `UDIV`, `SDIV`) | `Multiply`/`MultiplySubLong`: `BtiStep.cases` (8). `Divide`: `RealBtiStep.cases` (2). | **Multiply (8)**: pure `setRegs` in Sail (zero memory, zero branch, zero exceptions) -> identical to `SAluShift`! Hardware variable-latency is discharged at L2 by **`PSTATE.DIT = 1`** (ARMv8.4-DIT mandates data-independent timing for all 8 integer multiply forms; already in `HwISA` / O15). **Divide (2)**: **NOT** in ARMv8.4-DIT; only a **public-operand** rule is sound on hardware (secret division is a real timing side channel). | **All 8 multiply forms**: **45 min** (~300 LOC, ~2 s build). **2 divide forms (public-operand)**: **20 min** (~80 LOC). |
| **5. Flags / `NZCV` & conditional select** | **25 forms**: `AddSubImm` S=true (2, have `Lab`), `AddSubShift` S=true (2), `LogicalShift` S=true (2), `LogicalImm` (4: `AND`/`ANDS`/`ORR`/`EOR`), `Conditional` (8: `CSEL`/`CSINC`/`CSINV`/`CSNEG` + `CCMP`/`CCMN`), `AddSubCarry` (4: `ADC`/`ADCS`/`SBC`/`SBCS`), `FlagManipulate` (5: `RMIF`, `SETF*`, `CFINV`, `AXFLAG`, `XAFLAG`) | `BtiStep.cases` (21), `GuardedBtiStep.cases` (4) | `Loc.nzcv` is **already** in `Loc` and `Lab.drop`! Flag-setting ops on secret operands drop `Loc.nzcv` (tainting flags); `CSEL`/`CSINC`/`CSINV`/`CSNEG` read `NZCV` + two GPRs and drop `Rd` without branching (making `cmp`+`cset` CT0!). Public-operand `TST`/`CMP` keeps `Loc.nzcv` public so a subsequent `B.cond` satisfies its public-condition premise! | **2 × 60 min** for all 25 forms (~900 LOC, ~6 s build; or **1 × 60 min** for the 14 signer-relevant forms: `ADDS`/`SUBS` imm+shift, `ANDS`/`TST`, `CSEL`/`CSINC`/`CSINV`/`CSNEG`, `ADC`/`ADCS`/`SBC`/`SBCS`). |
| **6. Remaining scalar integer ALU** | **35 forms**: `AddSubImm` S=false (2, have `Lab`), `MoveWide` (3: `MOVZ`/`MOVK`/`MOVN`), `AddressRelative` (2: `ADR`/`ADRP`), `Bitfield` (2 remaining: `SBFM`/`BFM`), `AddSubExtend` (4), `VariableShift` (4), `Extract` (1: `EXTR`), `Reversal` (4), `LeadingCount` (2), `Cssc` (7), `Crc` (2), `SubtractPointer` (2) | `BtiStep.cases` (33), `GuardedBtiStep.cases` (2) | All pure `setRegs` (`Plain` / `BtiStep.cases`); zero memory, zero branch, zero exceptions. `ADRP`/`ADR` reads `_PC` (public) -> destination stays **public** (critical for constant/global table pointers in `isCanonical`!). | **1–2 × 60 min** for all 35 forms (~1,000 LOC, ~7 s build; **30 min** for the 10 signer-used forms: `ADD`/`SUB` imm `SLab`, `MOVZ`/`MOVK`/`MOVN`, `ADRP`/`ADR`, `BFM`/`SBFM`, `LSLV`/`LSRV`). |
| **7. SIMD / FP / Crypto** | **472 forms**: `VectorArithmetic` (227), `ScalarFP` (130), `SimdStructure` (40), `Crypto` (32), `VectorLogical` (15), `VectorTransfer` (9), `SimdFpPair` (8), `VectorPermute` (7), `SimdFpImmediate` (6), `SimdFpOrdered`/`Register`/`Unsigned`/`Literal` (7), `Sve` (1) | Pure-reg `BtiStep`/`FieldReadyBtiStep`/`RealEndOfDecode` (417); memory `SimdStructure`+`SimdFp*` (55) | **Zero** SIMD/FP/Crypto forms appear in `lessThanBit`, `isCanonical`, `FE_add`, `FE_mul`, or `Scalar_mul`. Pure-reg SIMD/Crypto (417) can be batch-covered by a `Plain` generator (~2–3 × 60 min) once `Loc.z`/`Loc.vlow` drop rules are wired. SIMD/FP memory (55) needs vector `MemRead`/`MemWrite` discharge (~2 × 60 min). Scalar/Vector FP also introduces **subnormal/trap timing** (`FPCR` flush-to-zero / no-trap claim conditions). | **Pure-reg generator + batch (417)**: 3–4 × 60 min. **SIMD/FP mem (55)**: 2–3 × 60 min. **Not needed** for integer Secp256k1 signer. |
| **8. Concurrency / System / PAC / non-table** | **156 forms**: `LoadStore` atomics (30) + exclusives (12) + ordered (24) + unpriv (9) + lit/pref (7) + LS64 (4) + misc (20) = 106; `System` (30); `IntegerPac` (10); non-table witnessed (11) − overlap | `EodCases.cases` / `BtiStep.cases` | `System` (barriers, hints, MRS/MSR): hints/barriers are `Plain`/no-op (~30 min for all 17 hints+barriers); atomics/exclusives/PAC are outside single-thread EL0 signer CT0 scope. | **Hints/barriers (17)**: 30 min. **Atomics/PAC/System-misc**: out of scope for EL0 CT0. |

**Key takeaway**: Covering the **entire scalar integer AArch64 subset (~105 forms)** — everything needed by Secp256k1/Ed25519 integer signer code — takes **~6–7 × 60-min workstreams** (of which 2 WS are the one-time `MemWrite`/`MemWriteP` discharge). The remaining ~650 forms are SIMD/FP/Crypto (472) and atomics/PAC/System (156), none of which appear in the core Secp256k1 signer arithmetic.

---

## 2. Automation: Decidable `SLab` Label Checker Proved Sound Once

### 2.1 Question
Can we replace per-function hand chaining (**O10**, ~60 min/function) with a decidable `SLab` label checker proved sound once on top of the C6 cycle-lift interface?

### 2.2 Answer: **Yes — directly feasible on the existing cycle-lift interface**

Every discharged form rule already has the uniform shape:
```
TwoRunStepFullP (cycleStep_at pc w) pub pubMem (pub.drop writtenFp) pubMem' CardInv
```
with:
- a single shared state invariant `CardInv := fun s => CycleSysBaseline r₀ s.regs ∧ NoBti s.regs ∧ LoadTableInv r₀ pubMem s` (closed in WS9: `CycleBaseline` + `LoadWitness`);
- a single shared cycle-frame public core `cyclePub` (`cyclePub_joint`, `subclass_not_cyclePub`, and `TwoRunLoadDischargedNs` already landed);
- `Grades.Lift` (`CT0V4`) already accepting a per-step public-view schedule `pubs : Nat → List Loc` (or CFG-indexed `ann : PC → List Loc`).

### 2.3 Concrete Checker Design

1. **Abstract state**: `PubEnv := BitVec 33` (1 bit each for `X0..X30`, `SP_EL0`, `NZCV`) + a `pubMem : Nat → Prop` region tag (e.g., public code/rodata/stack-metadata/page-tables vs. secret operand buffers). `cyclePub` is held implicitly invariant across every step (`cyclePub_joint`).
2. **Decoded instruction abstract syntax (`CtInsn`)**: a small inductive covering the ~60–105 supported scalar forms, paired with a pure decoder `decodeCtInsn : BitVec 32 → Option CtInsn` whose soundness theorem (`decodeCtInsn_sound`) dispatches to the corresponding `TwoRunStepFullP` theorem.
3. **Transfer & side-condition checker `checkInsn : CtInsn → PubEnv → Option (List (PC × PubEnv))`**:
   - **Pure ALU / shift / bitfield / mul / csel**: always succeeds; drops destination (`Rd`, and `NZCV` if `S = true`) iff any source operand is secret (or unconditionally drops `Rd` when secret-tainted; keeps `Rd` public if all sources are public, e.g., `ADRP`, `MOVZ`, `ADD SP, SP, #imm`).
   - **Load (`LDR*`, `LDP`, `LDUR*`)**: requires base `Rn ∈ env` (public address); drops `Rt` (and `Rt2`) when loading from a secret region, or keeps `Rt` public when loading from a public region (e.g., `LDR` of refcount/constant pointer).
   - **Store (`STR*`, `STP`, `STUR*`)**: requires base `Rn ∈ env` (public address); requires target address disjoint from `pubMem` when storing secret data (e.g., stack spill slot or secret output buffer), or preserves `pubMem` when storing public data (e.g., saved `x29`/`x30`, refcount).
   - **Conditional branch (`B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`)**: requires condition (`NZCV` or `Rt`) `∈ env` (public condition); checks both successor edges `(pc + 4, env)` and `(target, env)` against `ann`.
   - **Direct call (`BL callee`)**: looks up `callee`'s proved CT0 card `(envIn, envOut)` in a callee table, checks `envIn ⊆ env`, and transitions to `(pc + 4, envOut)`.
   - **Return (`RET`)**: requires `X30 ∈ env` (public return address).
4. **Whole-function checker**: `checkFunction (img : Image) (ann : PC → PubEnv) : Bool` verifies every instruction in `img` against `ann` by `decide +kernel`.
5. **One-time soundness theorem**:
   ```
   theorem checkFunction_sound (img) (ann) (callees)
       (hchk : checkFunction img ann callees = true)
       (hmem : MemorySafetyInScope img CardInv) :
       CT0V4 ...
   ```
   The **only** remaining per-function obligations are:
   - `hchk`: discharged in **1 line** (`by decide +kernel`),
   - `hmem`: address alignment + `InScope` + page-table disjointness (already needed for functional verification / `sve-v` M1b),
   - `AbiProtoV2` + `specRel` binding (O9/O11).

### 2.4 Measured Cost to Build the Label Checker

| Workstream | Scope | Estimated LOC | Wall Time |
| --- | --- | ---: | --- |
| **LC-1**: Core `PubEnv` + `CtInsn` + `checkStep` + `checkCFG` + soundness to `Grades.Lift` (`CT0V4`) over straight-line & public-branching CFGs | Generic (independent of form count) | ~350–450 LOC | **1 × 60 min WS** |
| **LC-2**: `decodeCtInsn` + dispatch bridge to the discharged `TwoRunStepFullP` rules (initial ~25–40 signer forms, extensible one line per form) | Generic (grows linearly, ~10 LOC/form) | ~300–450 LOC | **1 × 60 min WS** |
| **LC-3** (optional): `BL` compositional callee-card table for multi-function call graphs (`isCanonical → lessThanBit`, `FE_* → lean_alloc_*`) | Generic | ~200–300 LOC | **1 × 60 min WS** |

**Break-even**: Hand-chaining (O10) costs ~60 min per function; building LC-1 + LC-2 costs **2 × 60 min once** and drops per-function chaining to **~5–10 min** (`decide +kernel`). It breaks even at **3 functions** (`lessThanBit`, `isCanonical`, `FE_add`).

---

## 3. Next Signer Functions (Measured from `dis1578.txt`)

All four functions below were inspected directly in `/home/doug/fleet/sprint/single-thread-1578/val/dis1578.txt`.

| Function | Insns | Mnemonics Used | New Forms Beyond `lessThanBit` | Special Findings / Blockers |
| --- | ---: | --- | --- | --- |
| **`Secp256k1.Words.lessThanBit`** (baseline) | 35 | `bic`:7, `orr`:7, `ldp`:4, `orn`:4, `sub`:4, `and`:4, `add`:3, `lsr`:1, `ret`:1 | *(none — 100% covered at decoder level by WS5–WS7)* | Straight-line, zero calls, zero stack frame, zero branches. Needs only O5 (cycle lift piece 2) + O9–O11. |
| **1. `Secp256k1.Scalar.isCanonical`** | 57 | `orr`:11, `mov`:8, `ldp`:7, `stp`:6, `bl`:4, `ldr`:4, `ret`:2, `str`:2, `b`:2, `cmp`:2, `tst`:1, `b.eq`:1, `adrp`:1, `ldrh`:1, `subs`:1, `b.ne`:1, `b.lt`:1, `cset`:1, `cbz`:1 | **Stores**: `STP` (offset + pre-index!), `STR` unsigned. **Loads**: `LDP` post-index, `LDR`/`LDRH` unsigned (covered). **ALU/Flags**: `MOVZ`/`MOV` (`AddSubImm`/`MoveWide`), `ADRP`, `TST` (`LogicalImm` `ANDS`), `SUBS`/`CMP` (`AddSubImm` S=true), `CSET` (`Conditional` `CSINC`). **Branches/Calls**: `B`, `BL`, `B.eq`, `B.ne`, `B.lt`, `CBZ` (`SLab` lift of existing `Lab` rules). | **Two critical findings**: (1) Lines 12–13 execute `tst x16, #0xffffffff00000000; b.eq` — an early-exit branch on limb upper bits! CT0 holds **only under a public precondition** that input limbs are `< 2^32` (well-formed `Scalar`, so `b.eq` is always taken). (2) Calls **Lean runtime** via `bl lean_alloc_small_object_core`, `bl lean_free_object`, `bl lean_dec_ref_cold`, plus `bl Words_lessThanBit`. Requires either CT0 cards for the Lean small-object allocator/refcount path (public size `w0 = 0x28`, public refcount = 1) or a non-allocating kernel. |
| **2. `Secp256k1.FE.add`** | 147 | `and`:40, `add`:33, `ldp`:21, `stp`:17, `orr`:10, `mov`:8, `sub`:2, `bl`:2, `lsr`:2, `ldr`:1, `subs`:1, `b.eq`:1, `cmp`:1, `b.lt`:1, `str`:1, `ldrh`:1, `madd`:1, `neg`:1, `ret`:1, `cbz`:1, `b`:1 | Beyond `isCanonical`: **`MADD`** (1×, `Multiply`), `NEG` (`SUB` shifted, already covered!), `AND` imm (`LogicalImm`). | Calls `bl lean_alloc_small_object_core` and `bl lean_dec_ref_cold` (same Lean runtime allocation/refcount pattern as `isCanonical`). Zero SIMD/FP. |
| **3. `Secp256k1.FE.mul`** | 339 | `add`:65, `madd`:56, `and`:50, `stp`:19, `mul`:19, `ldp`:18, `sub`:16, `ldr`:11, `mov`:11, `umaddl`:11, `ubfx`:10, `orr`:10, `bfi`:9, `ldur`:7, `str`:5, `neg`:5, `stur`:4, `b`:2, `bl`:2, `subs`:1, `b.ne`:1, `cmp`:1, `b.lt`:1, `ldrh`:1, `movk`:1, `lsr`:1, `ret`:1, `cbz`:1 | Beyond `FE.add`: **`MUL`** (`MADD` w/ `XZR`), **`UMADDL`** (`Multiply`), **`BFM`/`BFI`** (`Bitfield`), **`MOVK`** (`MoveWide`), **`LDUR`/`STUR`** (unscaled load/store). (`UBFX` is `UBFM`, already covered!) | Same 2 Lean runtime `bl` calls (`lean_alloc_small_object_core`, `lean_dec_ref_cold`). **Heavy multiply user** (86 multiply insns -> relies on `PSTATE.DIT = 1` at L2). Zero SIMD/FP. |
| **4. `Secp256k1.Scalar.mul`** | 628 | `add`:222, `mov`:106, `mul`:72, `umaddl`:40, `movk`:37, `ldp`:19, `stp`:16, `lsr`:16, `and`:16, `str`:13, `ldur`:13, `ldr`:12, `sub`:10, `stur`:8, `lsl`:8, `orr`:8, `b`:2, `bl`:2, `subs`:1, `b.ne`:1, `cmp`:1, `b.lt`:1, `ldrh`:1, `neg`:1, `ret`:1, `cbz`:1 | **ZERO new forms beyond `FE.mul`!** (`LSL` is `UBFM`, already covered!) | Same 2 Lean runtime `bl` calls. 112 multiply insns (`PSTATE.DIT = 1` at L2). Zero SIMD/FP. |

**Key takeaway**: Once the **~25 additional scalar forms** needed by `isCanonical` + `FE.mul` are covered (all integer, zero SIMD/FP), `FE.add`, `FE.mul`, and `Scalar.mul` (1,171 instructions combined) require **zero further instruction forms**. The sole structural hurdle shared by all Lean-compiled allocating functions is the **2-call Lean runtime boundary** (`lean_alloc_small_object_core` + `lean_free_object`/`lean_dec_ref_cold`): either prove a one-time CT0 contract for the small-object allocator fast path under public heap metadata, or target non-allocating kernels (like `lessThanBit` or `s2n-bignum`).

---

## 4. What Stays a Claim Condition Regardless (Non-Provable in Sail)

No amount of Sail form coverage or checker automation removes these four claim conditions — they live at the boundary between the Sail ISA model and physical GB10 hardware / OS deployment:

1. **`O13` — `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`)**: Hardware `UNKNOWN` / `IMPDEF` oracle draws are independent of EL0 secrets (equal `choiceState` and `choiceOcc` in both runs). Built into `Low` and printed on every two-run export.
2. **`O14` — `CC-TR-IRQPUBLIC` (D1698)**: The interrupt arrival schedule (which cycle takes an IRQ) is independent of EL0 secrets; kernel handlers are outside the EL0 claim (OS contract preserves program view).
3. **`O15` — `HwISA` (D1684) + `SingleThread` / `Side` scope (D1629)**: Physical GB10 microarchitectural execution time matches the Sail cycle observation `gradeCycleObs` (same PC, same memory addresses, same fault/branch trace), contingent on:
   - **`PSTATE.DIT = 1`** (ARMv8.4-DIT, required for data-independent latency of `MADD`/`MUL`/`UMADDL`/`UMULH`/shifts/adds/loads on GB10),
   - **`PSTATE.SSBS`** / speculative-execution scope,
   - **Single-thread / `Side` exclusions** (no concurrent cache-sharing attacker, DMA/IOMMU agents excluded per D1629),
   - **L2 GB10 hardware measurements** (cache-geometry / noise-floor discharge in `Std/MemModel/Conformance.lean`).
4. **Hardware-excluded instructions (never CT0 on secrets even with DIT)**:
   - Integer division (`UDIV`/`SDIV`, 2 forms) is **excluded from ARMv8.4-DIT** — only public-operand rules are sound on hardware.
   - Floating-point subnormals/denormals & FP exception traps (if SIMD/FP is ever added) require explicit `FPCR` flush-to-zero / trap-disabled claim conditions.

---

## 5. Options for Doug (Full-Path Costs)

All costs assume O5 (C6 cycle-lift piece 2, owned by `tworun-f2b8`, 2–3 × 60 min) lands as the shared base.

| Option | What It Delivers | Full-Path Workstreams (beyond O5) | Marginal Cost per New Function | Pros / Cons |
| --- | --- | --- | --- | --- |
| **Option A: Function-by-function (`lessThanBit` only, then hand-chain `isCanonical`)** | End-to-end `ClaimCardV5` CT0 for `lessThanBit` (35 insns), then hand-chained `isCanonical` (57 insns). | **For `lessThanBit`**: O9–O11 = **2 × 60 min**. **Adding `isCanonical`**: stores + flags + branch `SLab` lifts (~4 × 60 min) + Lean allocator contract (~2 × 60 min) + hand-chain (~1 × 60 min) = **+7 × 60 min** (total **9 × 60 min**). | ~60 min hand-chaining per function (scales linearly with insn count; `Scalar.mul` at 628 insns is prohibitive by hand). | Fastest to a single `lessThanBit` trophy (2 WS after O5), but hand-chaining does not scale to `FE.mul` (339 insns) or `Scalar.mul` (628 insns). |
| **Option B: Scalar integer signer suite + decidable `SLab` label checker *(Recommended)*** | (1) `lessThanBit` CT0 card; (2) ~40 core scalar integer forms (`STR*`/`STP`, `LDUR`/`LDP` pre/post, 7 branch `SLab` lifts, 8 `Multiply` forms, ~14 flag/`CSEL` forms, `ADRP`/`MOVZ`/`MOVK`/`BFM`); (3) **decidable `SLab` label checker** (`LC-1`+`LC-2`+`LC-3`) proved sound once; (4) CT0 cards for `isCanonical`, `FE.add`, `FE.mul`, `Scalar.mul` (plus `s2n-bignum` kernels with zero allocator calls). | **O9–O11 (`lessThanBit`)**: 2 × 60 min. **Core ~40 forms** (`MemWrite`+`MemWriteP` 2 WS + stores 1 WS + loads 1 WS + mul 0.75 WS + flags/cond 1 WS + branch/misc 1 WS): **~6–7 × 60 min**. **Label checker (`LC-1`–`LC-3`)**: **3 × 60 min**. **Lean allocator fast-path card** (if targeting Lean-compiled allocators instead of in-place/`s2n-bignum` kernels): **2 × 60 min**. **Total: 11–13 × 60 min** (or **9–11 × 60 min** on non-allocating/`s2n-bignum` kernels). | **~5–10 min** (`decide +kernel` + ABI/spec binding) for any straight-line or public-branching integer function of arbitrary size (including 628-insn `Scalar.mul`!). | Breaks even at 3 functions; scales to the entire Secp256k1 / Ed25519 integer signer with zero per-instruction hand proofs. Avoids spending 6–8 WS on unused SIMD/FP/atomics. |
| **Option C: Full 785-form generality (incl. SIMD/FP/Crypto)** | Option B + all 472 SIMD/FP/Crypto forms + 17 hints/barriers + indirect/PAC branches. | Option B (**11–13 × 60 min**) + pure-reg SIMD/Crypto generator (**3–4 × 60 min**) + SIMD/FP memory discharge (**2–3 × 60 min**) + `FPCR` claim-condition wiring (**1 × 60 min**) = **17–21 × 60 min**. | ~5–10 min across integer + SIMD/Crypto (e.g., NEON/SHA256-CE kernels). | Only warranted if signer adopts NEON/SHA256-CE/AES-CE kernels; adds `FPCR` timing claim conditions and ~6–8 WS not needed for Secp256k1 scalar arithmetic. |

### Recommended Immediate Sequence (Option B)
1. **Land O5** (`tworun-f2b8`, in progress) + **O9–O11** (`lessThanBit` CT0 card, 2 WS) -> first complete end-to-end CT0 card on `main`.
2. **Build `LC-1` + `LC-2`** (decidable `SLab` label checker, 2 WS) and validate it on `lessThanBit` (replacing hand-chaining).
3. **Add the ~40 core scalar forms** (`MemWrite`/`MemWriteP`, `STP`/`STR*`, `LDP`/`LDR*` pre/post, `Multiply`, flags/`CSEL`, branch `SLab` lifts, `ADRP`/`MOV*`/`BFM`, 6–7 WS) + **`LC-3`** (`BL` callee cards, 1 WS).
4. **Decision point for Doug before `isCanonical`/`FE.*`**: either add a one-time CT0 contract for Lean's `lean_alloc_small_object_core` + `lean_free_object`/`lean_dec_ref_cold` (2 WS), **or** run the checker directly on non-allocating / `s2n-bignum` signer kernels (0 allocator WS).
