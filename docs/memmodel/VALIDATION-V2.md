# V1/V2 Differential Validation Report (`catalogue/aarch64`, 86/86 PASS)

- **Reference oracle**: `herd7` `7.59`, Rev `6a13e0317dd86e475fbda7ace20e49509e2060c3` (`~/fleet/tools/herdtools7-7.59/bin/herd7`)
- **Lean model under test**: `IsaWitness.Std.MemModel.Check.checkConsistent` (proved equivalent to `Cat.Consistent` by `checkConsistent_iff`, zero `sorry`, zero `native_decide`, standard axioms only)
- **Harness**: `tools/memmodel/validate_herd.py` driving compiled `.axout/memmodel-runner` (`IsaWitness/Std/MemModel/Runner.lean`)
- **Methodology**: For each `.litmus` test, run normal `herd7` to obtain the exact set of allowed final states; run `herd7 -through all -show all -showevents all -doshow po,rf,co,rmw,amo,lxsx,sm,iico_data,iico_ctrl,iico_order` to emit all candidate executions (both allowed and forbidden); transitively close `po` and `co` from the Hasse `.dot` output; evaluate every candidate with Lean `Check.checkConsistent`; verify exact set equality of Lean-allowed final states vs `herd7`-allowed final states.

## Results (`~/fleet/src/herdtools7-7.59/catalogue/aarch64/tests/`, 86 tests)
| Slice | Tests | Passed | Mismatches | Skipped | Wall |
|---|---:|---:|---:|---:|---:|
| Slice 1 (`0..29`, + signed int8/16 format fix) | 30 | 30 | 0 | 0 | 97.2 s + 2.2 s |
| Slice 2 (`30..57`) | 28 | 28 | 0 | 0 | 89.2 s |
| Slice 3 (`58..85`) | 28 | 28 | 0 | 0 | 102.9 s |
| **Total** | **86** | **86** | **0** | **0** | **~289 s** |

Covers: `2+2W*`, `CAS+data*`, `CoRR/CoRW1/CoRW2/CoWR/CoWW`, `InitNegInt*`/`IntNeg*`, `LB*` (BEQ, CAS, CSEL, SWP, LDADD, STADD, data-rmw, rel), `MP*` (dmb.sy, rel+acq, rel+acqpc, CAS/LDADD/SWP + NoRet + dmb.ld + addr/ctrl/data/rmw-lrs), `R*`, `S*`, `SB*` (CAS/SWP/rel-acq/rel-acqpc/dmb.sys), `STABLE`, `Small`.
