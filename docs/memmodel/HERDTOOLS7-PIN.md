# Pinned herdtools7 and Toolchain Manifest (D1589 AX-model)

## Upstream herdtools7 Snapshot
- **URL**: `https://github.com/herd/herdtools7.git`
- **Tag**: `7.59` (annotated tag object `96c30d37fe421c9e4c9e228cd49cb3abd1d8ae05`)
- **Commit SHA**: `6a13e0317dd86e475fbda7ace20e49509e2060c3`
- **Alignment**: Matches ArmFull Sail source (`rems-project/sail-arm` `7d0581642d0e3aaca367bbc5650aca7c53057543`, `arm-v9.4-a/src`).
- **Local clone on GB10**: `~/fleet/src/herdtools7-7.59` (offline after initial fetch; `herdtools7-asl-pseudocode` skipped per D1589).
- **Installed binary prefix on GB10**: `~/fleet/tools/herdtools7-7.59/bin/herd7`

## Pinned EL0 Core `.cat` SHA-256 Manifest (`herd/libdir/`)
| File | SHA-256 |
|---|---|
| `aarch64.cat` | `c5040e8b7de20a68d9e0ee67e950013d85c1747fd63983faf9ce830651cfef1b` |
| `aarch64hwreqs.cat` | `0d24db3b580dcaee96b025c3e9ad6b33217e4e34dd79a3765703eaaede1f1697` |
| `aarch64deps.cat` | `89595e6fbb1b875a562144a70d67b31d149c41ca9ec088f50198d4adc616a3b7` |
| `aarch64util.cat` | `c9148abc267240a3e4866c866928c7260d9a3435ad5eb9e48d3e5a9e40af35f2` 
| `aarch64fences.cat` | `6929b8da3d3ec6230997a4cdb99da6f9f8f0640cd5637ccfbefd749c8f6a7219` |
| `aarch64loc.cat` | `2583f3f79362ee94336271f0fb11ca6a262a023486bc66ed30c3d9de54c90fa5` |
| `cos.cat` | `0c0efa30bae59a171bc676fe8002108dee7294a17ede5d9c26ce7ae4c370fbb9` |
| `stdlib.cat` | `aaf710a8c80bfa9ae673ca9b8ec0a467c773705b9e5b8e6352edf90b30494755` |

## Pinned GB10 OCaml / opam Toolchain
- **opam binary**: `2.3.0` (`arm64-linux`, SHA-256 `c363d070b1771b6830c6806eb9fd5ff1a54d0fe97bf389cd2dff20b6d203b2ad`)
- **opam root / switch**: `~/fleet/tools/opam-ax`, switch `ax-4.14.2`
- **OCaml**: `ocaml-base-compiler.4.14.2`
- **Build deps**: `dune.3.25.0`, `menhir.20260209`, `zarith.1.14`, `logs.0.10.0`, `conf-which.1`, `conf-gmp.5` (headers from Ubuntu `libgmp-dev_2:6.3.0+dfsg-2ubuntu6.1_arm64.deb`, SHA-256 `f69fec9640bd3a21d1346aa15867b6f7c66a426a15ff902d29e5fb07e7844294`).
