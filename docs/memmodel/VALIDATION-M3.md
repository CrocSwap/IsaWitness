# M3 Mixed-Size Differential Validation Report (`catalogue/aarch64-mixed`, 20/20 PASS)

- **Reference oracle**: `herd7 -variant mixed` (`7.59`, Rev `6a13e0317dd86e475fbda7ace20e49509e2060c3`)
- **Lean model under test**: `Check.checkConsistent Variant.gb10EL0Mixed` (byte-range `Event.overlapsLoc` + `sca-class` via `sm` edges)
- **Harness**: `tools/memmodel/validate_herd.py --mixed` (4-way candidate sharding for tests >40 candidates)

## Results (`~/fleet/src/herdtools7-7.59/catalogue/aarch64-mixed/tests/`, 20 tests)
| Slice | Tests | Passed | Mismatches | Skipped | Wall |
|---|---:|---:|---:|---:|---:|
| Slice 0..1 (`2+2W+posb0b0+posb1b1`, `2+2W+posw0w0+posw4w4`, 324 cands each) | 2 | 2 | 0 | 0 | 66.8 s |
| Slice 2..11 (`CO-MIXED-20cc*`, `CoRR+amo/rmw*`, 5x `CoRW2*`, `LB+...+MIXED+H`) | 10 | 10 | 0 | 0 | 78.0 s |
| Slice 12..19 (`LB+...+MIXED`, `MP+HAmo/QAmo*`, `MP+dmb.sy*`, `MP-Koeln`, `SmallEndian`) | 8 | 8 | 0 | 0 | 55.4 s |
| **Total (`aarch64-mixed`)** | **20** | **20** | **0** | **0** | **200.2 s** |

**Combined V2 + M3 corpus total**: **106 / 106 PASS** (`86` `aarch64` + `20` `aarch64-mixed`, `0` mismatches, `0` skipped).
