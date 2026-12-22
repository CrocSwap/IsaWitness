# Building and checking IsaWitness

The [README](../README.md) has the short version. This page covers the details.

## What you need

- **[`elan`](https://github.com/leanprover/elan)**, the Lean version manager. It reads [`lean-toolchain`](../lean-toolchain) and
  installs the right Lean for you:
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git** and **Python 3.10 or later**.
- **16 GB of memory.** Each Lean process may use up to 12 GB.
- **About 15 GB of disk**, for the checkout and build output.

## Building

```sh
git clone https://github.com/CrocSwap/IsaWitness.git
cd IsaWitness
lake build
```

The first build takes about 45 minutes on 20 cores, and longer on fewer cores.

Later builds only redo what changed, which usually takes seconds to minutes. IsaWitness needs no other Lean packages
beyond what is in this repository.

## Checking

`lake build` checks every proof. Two further commands check the rules this repository holds itself to.

**Quick checks**, about 35 seconds and no build needed. They look at how modules may depend on each other and scan for
shortcuts we don't allow:

```sh
python3 tools/checks/rwcheck.py static . HEAD HEAD
```

**Full checks**, which also rebuild, replay the generated files and confirm that the released results depend only on
Lean's three standard axioms:

```sh
python3 tools/checks/rwcheck.py land . . HEAD
```

The full checks run on any machine. Timings tied to our own hardware are skipped elsewhere and reported as skipped.

Two settings are optional: `ISAW_LAND_STORE` chooses where logs and timings go, and `ISAW_C19_WORD_PINS` replaces the
bundled `tools/checks/c19-word-pins.sha256`.

## Finding your way around

| Path | What's there |
|---|---|
| `model/` | The Arm architecture in Lean, and the sources it was generated from |
| `IsaWitness/ModelIface/` | The only part allowed to use the model directly |
| `IsaWitness/UserView/` | The simple description of each instruction |
| `IsaWitness/Chip/` | Facts about GB10 |
| `IsaWitness/Release/Export/` | **Start here if you want to use the results** |
| `NAMESPACES.tsv` | Which parts may depend on which |
| `tools/checks/` | The checks described above |
