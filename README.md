# IsaWitness

**Prove things about Arm machine code against the real architecture, without carrying the whole architecture in every proof.**

## What This Is

IsaWitness contains:

- **The full 64-bit Arm architecture in Lean (`model/`).** Derived via [Sail](https://github.com/rems-project/sail) from Arm's machine-readable specification, with the pinned Lean Sail runtime vendored under `vendor/lean-sail/`.
- **A user's-eye view of the machine (`IsaWitness/UserView/`).** A smaller description of what one EL0 instruction does to user-visible registers and memory.
- **A machine-checked proof connecting them (`IsaWitness/{Base,Forms,Arch,Cycle,Std,Release}/`).** Every proof is checked by Lean's kernel with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no external solvers.
- **A concrete chip profile (`IsaWitness/Chip/`).** Discharges the chip-side conditions for NVIDIA GB10.

## Prerequisites

- **Lean 4 toolchain** (exact version in [`lean-toolchain`](lean-toolchain), currently `leanprover/lean4:v4.35.0`), installed via [`elan`](https://github.com/leanprover/elan):
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git** and **Python 3.10+**.

## Clone and Build

```sh
git clone https://github.com/CrocSwap/IsaWitness.git
cd IsaWitness
lake build
```

`IsaWitness` is self-contained: its only Lake dependency is the local `model/` package.

### Resource Expectations

- **RAM:** >= 16 GiB (each Lean job uses `-M12288`, 12 GiB cap).
- **Disk:** ~15 GiB (checkout + `.lake/build` artifacts).
- **Build time:** ~15–25 min cold on 20 cores (~45–60 min on 4 fast cores); incremental builds take seconds to minutes.

## Running the Gates

Static layering, naming, reachability, banned-tactic, vacuity, and C19 boundary checks (no build required, ~35 s):

```sh
python3 tools/checks/rwcheck.py static . HEAD HEAD
```

Full soundness, generator, build, instance-value, and H1 axiom-closure check (runs anywhere; on non-GB10 hosts, A725 core-pinning/timing is reported as skipped while all soundness and layering gates run in full):

```sh
python3 tools/checks/rwcheck.py land . . HEAD
```

Set `ISAW_LAND_STORE=/path/to/dir` to override the timing/log store directory (defaults to a temporary directory on non-GB10 hosts) and `ISAW_C19_WORD_PINS` to override the vendored `tools/checks/c19-word-pins.sha256`.

## Repository Layout

- `NAMESPACES.tsv`: namespace graph and layering rules (enforced by `rwcheck.py`).
- `model/`: Sail-generated Arm model (`ArmFull`) and `Sail` runtime symlink.
- `IsaWitness/ModelIface/`: only namespace permitted to import `model/`.
- `IsaWitness/{Base,Forms,Arch,Cycle,UserView,Chip,Tactics,Std,Release}/`: layered specification, proofs, GB10 discharge, and exported release theorems (`IsaWitness/Release/Export/`).
- `tools/checks/`: `rwcheck.py`, `iw_boundary.py`, and self-tests.

## License and Trademarks

Apache-2.0 covers first-party material, with copyright held by Crocodile Labs Inc. Third-party terms apply separately.
[License](LICENSE) · [Notice](NOTICE) · [Upstream licensing inquiry](https://github.com/rems-project/lean-sail/issues/24)

Arm is a registered trademark of Arm Limited (or its subsidiaries or affiliates) in the US and/or elsewhere. NVIDIA and
DGX Spark are trademarks of NVIDIA Corporation. IsaWitness is an independent project. `ArmCert` and `ArmFull` are
technical identifiers in the Lean source. Neither identifier denotes Arm sponsorship, endorsement or certification.
