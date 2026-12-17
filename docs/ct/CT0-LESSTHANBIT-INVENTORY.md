# CT0 Roadmap Inventory: `Secp256k1.Words.lessThanBit` over Sail Cycles (D1712)

Generated from canonical `IsaWitness` `main` at **`5e743dcc72b`** (2026-12-16) and the pinned
signer ELF disassembly (`lp_secp256k1_Secp256k1_Words_lessThanBit`, `PHASE-C-ARCH.md` §5,
`V1Signer872aWordsLessThanBitImage.lean`, 35 straight-line AArch64 instructions, 9 distinct forms).

Target claim: `ProtoClaimCardV2.typed.base.HoldsCT0` (i.e. `CT0V4` over `modelCycleStep real :=
fun s t => (__TopLevel (real := real) () : SailM Unit) s = .ok () t`) for
`Secp256k1.Words.lessThanBit` (256-bit constant-time comparison reading two boxed 4-limb `Words`
objects at `x0+8/24` and `x1+8/24`, returning `UInt64` in `x0`).

---

## 1. Form Coverage Audit (9 Distinct Forms, 35 Instructions)

All 9 forms already have `FormData` and `FormData.Step` in `IsaWitness/Forms/` and
`IsaWitness/Release/Export/FormsStep*`. Because `lessThanBit` loads secret 64-bit limbs into GPRs,
all 7 ALU/shift forms and `LDP` **must** propagate taint on secret operands (drop destination GPR(s)
from `pub`); `publicForm_twoRunFull` (which requires all read operands in `pub`) does **not**
suffice for secret limbs.

| # | Opcode (count) | Exact `IsaWitness.Form` & `FormData.Step` | Existing Two-Run Rule(s) on `5e743dcc72b` | Status & Gap |
|---|---|---|---|---|
| 1 | `ORR` shifted-reg (7) | `orr_log_shift_aarch64_instrs_integer_logical_shiftedreg` (`Forms.LogicalShift.Orr.data`, `FormsStepDataProcRegA.step_orr_shift_data`) | `publicForm_twoRunFull` only (public operands only); **no** taint-propagating `SLab` rule | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 2 | `BIC` shifted-reg (7) | `bic_log_shift_aarch64_instrs_integer_logical_shiftedreg` (`Forms.LogicalShift.Bic.data`, `FormsStepDataProcRegA.step_bic_shift_data`) | `publicForm_twoRunFull` only; **no** taint-propagating `SLab` rule | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 3 | `SUB` shifted-reg (4) | `sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg` (`Forms.AddSubShift.Sub.data`, `FormsStepDataProcRegA.step_sub_shift_data`) | `publicForm_twoRunFull` only (`TwoRunAddSubImm.sub_twoRunFull` is immediate, not shifted-reg) | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 4 | `ORN` shifted-reg (4) | `orn_log_shift_aarch64_instrs_integer_logical_shiftedreg` (`Forms.LogicalShift.Orn.data`, `FormsStepDataProcRegA.step_orn_shift_data`) | `publicForm_twoRunFull` only; **no** taint-propagating `SLab` rule | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 5 | `AND` shifted-reg (4) | `and_log_shift_aarch64_instrs_integer_logical_shiftedreg` (`Forms.LogicalShift.And.data`, `FormsStepDataProcRegA.step_and_shift_data`) | `publicForm_twoRunFull` only; **no** taint-propagating `SLab` rule | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 6 | `ADD` shifted-reg (3) | `add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg` (`Forms.AddSubShift.Add.data`, `FormsStepDataProcRegA.step_add_shift_data`) | `publicForm_twoRunFull` only (`TwoRunAddSubImm.add_twoRunFull` is immediate, not shifted-reg) | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 7 | `LSR` / `UBFM` (1) | `ubfm_aarch64_instrs_integer_bitfield` (`Forms.Bitfield.Ubfm.data`, `FormsStepDataProcImm.step_ubfm_data`) | `publicForm_twoRunFull` only; **no** taint-propagating `SLab` rule | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.*_twoRunFull` |
| 8 | `LDP` 64-bit signed offset (4) | `ldp_gen_aarch64_instrs_memory_pair_general_offset` (`Forms.LoadStore.LdpOffset.data`, `FormsStepLoadStorePair.step_LdpOffset`) | `Release.Export.TwoRunLdpDischarged.ldpOffset_twoRunFull_discharged` (WS6 `9dcfdb0c8b1` `MemReadPPair` + WS7 `Forms.TwoRun.SLdp` / `Release.TwoRun.MemReadPProof`, covering both `inQuantity16` single read and 2× half-width split, normal + fault) | **DEPRECATED (`hexc`-vacuous at EL0; superseded by `TwoRunCycleLdpX.ldp_decodeExecute_spairWX`)** |
| 9 | `RET` (1) | `ret_aarch64_instrs_branch_unconditional_register` (`Forms.Branch.RET.data`, `FormsStepBranchGcs` / `step_ret`) | **EXISTS** on `Lab`: `Release.Export.TwoRunBranchProfile.ret_twoRunP` (under `ProfInv`, `X30` public) | **CLOSED (WS5)**: `Release.Export.TwoRunAluShift.ret_twoRunFull_sl` |

Note: Forms 1–7 are all pure register-to-register `setRegs`-style `BtiStep` forms (zero memory
calls, zero exceptions, destination `Rd` leaves `pub`), so a single generic taint-propagating
`SLab` combinator covers all 7 forms in one workstream.

---

## 2. Complete Remaining Obligations (from `main` `5e743dcc72b` to CT0 ClaimCard)

| ID | Obligation | Kind | Scope | Owner | Estimate | Notes / Dependencies |
|---|---|---|---|---|---|---|
| **O1** | Taint-propagating `SLab` two-run rules for the 7 ALU/shift forms (`ORR`, `BIC`, `SUB`, `ORN`, `AND`, `ADD` shifted-reg, `UBFM`/`LSR`) | `proof` (**CLOSED WS5**) | generic | `launch-1` | done (`TwoRunAluShift`) | One generic `setRegs`-taint `SLab` combinator + 7 form instantiations; `Rd` drops from `pub`; preserves `LoadTableInv` / `S.sinv`. |
| **O2** | `LdpOffset` (`LDP` 64-bit signed offset) `SLab` two-run rule + `Mem.Call.readP` discharge (both 16-byte aligned and 8-byte-aligned 2×8-byte split, normal + fault) | `proof` | generic | `launch-1` | **SUPERSEDED (`hexc`-vacuous at EL0; see `CT0-O9B-LDP-HEXC.md` / `spairWX`)** | `ModelIface/Step/TwoRun/MemReadPPair.lean` + `Forms/TwoRun/SLdp.lean` + `Release/TwoRun/MemReadPProof.lean` + `Release/Export/TwoRunLdpDischarged.lean` (`Rt`, `Rt2` drop from `pub`, no `MemReadPair`). |
| **O3** | `RET` `SLab` lift (`ret_twoRunFull_sl` carrying `ProfInv ∧ sinv`) | `proof` (**CLOSED WS5**) | generic | `launch-1` | done (`TwoRunAluShift`) | Reuses `TwoRunBranchProfile.ret_twoRunP`; `X30` stays public. |
| **O4** | `TpiChoicePair` + `QuietChoicePair` (`PMUEvent PMU_EVENT_INST_SPEC`, `SPEPreExecution ()`) reads-frame discharge (`pollLocs` / `midLocs`) | `OPEN premise` → `proof` | generic | `launch-1` | **CLOSED** (WS8) | One generic reads-frame bridge `ModelIface.Step.TwoRun.choiceAgree_of_query_requires` (`CycleChoice.lean`) + `Release.TwoRun.CycleChoice.{tpiChoicePair_discharged, pmuInstSpec_quietChoicePair_discharged, spePre_quietChoicePair_discharged}` exported from `Release.Export.TwoRunCycle`. |
| **O5** | C6 cycle lift piece 2: user body (`userPrefix; Fetch; Decode; EndOfInstruction`) + instruction-fetch pairing under `TablesPublic` + `topLevel_of_body` stitch to `modelCycleStep` | `proof` | generic | `tworun-f2b8` | 2–3 × 60 min | Composes piece 1 (`TwoRunCycle`: `cycleDraws_spair`, `takePending_spair_instr`, `resetCheck_spair`) with decoder-level `SPairAt`/`SPairAtE` rules to produce `TwoRunStepFullP` for `modelCycleStep real`. |
| **O6** | WS4 MED-1: Fault-branch `SLow`-at-exception gap (`FaultPostRel` lacks user regs, `choiceState`, `choiceOcc`, `sinv`) | `OPEN premise` (**CLOSED WS9**) | generic | `launch-1` | **CLOSED** (WS9) | Formalized explicit `OPEN` `FaultSLowPair` in `Release/TwoRun/MemReadProof.lean`, exported & cited in `TwoRunLoadDischarged.lean` and `TwoRunLdpDischarged.lean` (single-step `TwoRunStepFullP` unaffected; Phase C CT join past a resolved Data Abort consumes `FaultSLowPair`). |
| **O7** | WS4 MED-2: Unconditional non-vacuity inhabitant of `LoadTableInv` + cycle preservation of `SysBaseline` (`hcard_step`) | `proof` (**CLOSED WS9**) | generic | `launch-1` | **CLOSED** (WS9) | `Release/TwoRun/CycleBaseline.lean` proves `EdscrFixed`, `pipeReg_id_of_edscr_fixed`, `loadTableInv_pipeReg`, and `CycleSysBaseline` preserved across all cycle-frame writes (`TwoRunCycle`); `Release/TwoRun/LoadWitness.lean` constructs concrete GB10 VHE EL20 witness with `el20State_edscr_fixed`, `el20State_noBti_loadTableInv`, and `el20State_distinct_secret_pair` (`TwoRunLoadDischarged`). |
| **O8** | WS4 LOW-1: `Std/MemModel/Conformance.lean` doc update (add DMA/IOMMU agents to `Side` exclusions + cite D1629) | `release-gate` (**CLOSED WS5**) | generic | `launch-1` | done (`Conformance.lean`) | Doc-only precision fix from Reviewer-2 WS4 LOW-1. |
| **O9** | `specRel` named-def release item (`ClaimCardV5` / `TypedClaimCard` / `ProtoClaimCardV2`) | `release-gate` | generic + function-specific | `launch-1` / `sve-v` | 30 min | Define a named `def lessThanBitSpecRel : (State → State) → Prop` (referencing `sve-v`'s `Words.lessThanBit` functional theorem) and ensure the release gate rejects ad-hoc lambdas for `specRel` in `ClaimCardV5`/`ProtoClaimCardV2`. |
| **O10** | Function-level 35-cycle chaining for `Secp256k1.Words.lessThanBit` (`TwoRunStepFullP` × 35 → `CT0V4` via `Grades.Lift`) | `proof` | **function-specific** | `launch-1` / `tworun-f2b8` | 60 min (after O1–O5, O7) | Chain the 35 straight-line cycles using `Grades.Lift` (`CT0Return` / `CT0V4` with per-step `pubs : Nat → List Loc` tracking taint of scratch GPRs `x8..x14`, `x0`, while `x0`/`x1` pointers, `x30`, `SP_EL0`, and page tables stay in `pub`/`pubMem`). |
| **O11** | Concrete `ProtoClaimCardV2` / `ClaimCardV5` instance for `Secp256k1.Words.lessThanBit` (`HoldsCT0`) | `proof` + `release-gate` | **function-specific** | `launch-1` / `sve-v` | 45 min (after O9–O10) | Pin `binarySha256`, `entryPC`, `img` (35 words), `gb10GradeConfig` + admissibility, `AbiProtoV2` (two `.ptr .sec` args `x0`/`x1` of 32B each at offsets +8..+40, `.gpr1 .sec` return `x0`), `specRel` witness from `sve-v` M1b, and `InvAdmissibleV4` non-vacuity. |
| **O12** | Phase C CT join for interleaved kernel events (interrupts + resolved faults) | `proof` | generic | `sve-v` / `tworun-f2b8` | 60–90 min (post-M1b') | Decompose paired real runs with equal interrupt points (`CC-TR-IRQPUBLIC`) into paired `.instr` Sail cycles + identical kernel events; depends on O5, O6 (`FaultSLowPair` if faults occur), and OSWitness B2/B3. |
| **O13** | `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`) | `claim condition` | generic | Doug / release-gate | — (non-provable modeling condition) | Hardware UNKNOWN / IMPDEF draws are independent of EL0 secrets (equal `choiceState` & `choiceOcc` in both runs). Already built into `Low` and printed on every two-run export. |
| **O14** | `CC-TR-IRQPUBLIC` (D1698) | `claim condition` | generic | Doug / release-gate | — (non-provable deployment condition) | Interrupt arrival schedule (which step takes an IRQ) is independent of EL0 secrets; kernel handler is outside the claim (OS contract preserves program view). |
| **O15** | `HwISA` (D1684) + `SingleThread` / `Side` scope (hardware timing equivalence to Sail cycle events) | `OPEN premise` / `claim condition` | generic (discharged at L2 for GB10 per D1629) | `l6-prove-9e33` / Doug | — (outside IsaWitness Sail proof) | Hardware microarchitectural execution on GB10 matches Sail cycle `gradeCycleObs` (under `DIT`/`SSBS` and L2 cache-geometry/noise premises). |

---

## 3. Generic vs. Function-Specific Summary

- **Generic infrastructure (reusable across all signer functions)**: O1, O2, O3, O4, O5, O6, O7, O8, O9 (gate rule), O12, O13, O14, O15.
  Once O1–O5 and O7 are landed, **every** straight-line or branching function using `{ORR, BIC, SUB, ORN, AND, ADD shifted, UBFM/LSR, LDP, LDR*, STR*, ADD/SUB imm, B/BL/BCond/CBZ/CBNZ/TBZ/TBNZ/RET}` gets per-cycle `TwoRunStepFullP` for free.
- **Function-specific to `Secp256k1.Words.lessThanBit`**: O9 (`lessThanBitSpecRel` def), O10 (35-step `pubs` taint schedule + chaining), O11 (`ProtoClaimCardV2` instance + ELF/ABI binding).
