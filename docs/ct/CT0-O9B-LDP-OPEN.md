# CT0 O9b LDP words: OPEN ledger (btypenext)

Status of the LDP rules for the CT0 `lessThanBit` LDP words (0, 1, 12, 15). They landed as
infrastructure (reviewer-2, 2026-12-17) and **are not a CT0 claim**. Each row stays OPEN until its
D2049 witness is reviewed. The witness must be a named theorem showing that its hypotheses hold
together.

| ID | Item | Module | Status | Witness owed |
|---|---|---|---|---|
| L1 | `ldp_decodeExecute_spairW` (LDP decode step at any `I` giving `LoadReady`, `WalkRegsEq` pairs) | `Release/TwoRun/CycleDecLdpW.lean` | **OPEN** | CT0 instance at `stK` under `ltbS k` carrying `LdpScope` (`o9b_spairY_nonvacuous`, btypenext, after repin) |
| L2 | `ldp_decodeExecute_spairR` / `ldp_decodeExecute_spairY` | `Release/TwoRun/CycleDecLdpR.lean` | **OPEN** | as L1 (`spairR` is the general rule under `spairW`) |
| L3 | `memReadP_spairAtE_dischargedW` (read pair on `WalkRegsEq`, O11-load) | `Release/TwoRun/MemReadPProofW.lean` | **OPEN** (statement reviewed OK) | consumed by L1's witness |
| L4 | `LdpScope` and its in-step frames (`regs_mem`, `occ`, `see`, `writeX64`, `applyUpdate`) | `Release/TwoRun/LdpScope.lean` | frames proved; **OPEN** as a CT0 premise | `ldpScope_stK` (LdpScope at `stK` for each LDP `va`; note `TCR_EL2.HA = 1`), from CardEntry/Inv, not a premise |
| L5 | survival of `LdpScope` across the ALU/RET steps between LDP words | CertiFFI `CT0Frame` (tworun) using `GprsScope` | **OPEN** | tworun |

Tag: `LdpOffset.tc x = (Rn ≠ 31) = true` for all four words, matching `PairAlignedInScopeAtP va 16 true`.
