# IsaWitness

**Prove what Arm machine code does, against the full definition of the processor.**

Arm publishes a precise, machine-readable definition of its 64-bit architecture. It is the best available answer to
"what does this instruction do?", and it is enormous. Even a simple `ADD` passes through instruction fetch, address
translation, privilege checks and interrupt handling before it adds anything.

IsaWitness brings that definition into [Lean](https://lean-lang.org), a proof assistant, and does the hard part once.
For each instruction it covers, it gives a much simpler description and proves that the simple version really does follow
from the full one, under conditions it spells out. You reason about registers and memory. The connection to the whole architecture is already checked.

## Why you might care

Most tools for reasoning about machine code start from a hand-written summary of the processor. If the summary is
wrong, so is everything built on it, and nobody finds out until something breaks.

IsaWitness may be useful if you:

- **verify low-level code**, such as cryptography, runtimes, memory allocators or compiler output, and want the
  processor model to be something you can check;
- **build compilers, lifters or binary analysis tools** and want a reference for what an instruction means;
- **do research** on instruction sets, memory models or timing side channels, and need a model you can prove things about.

If your work is about several threads, read about the
[known defect](docs/TRUST-BASE.md#known-defect-more-ordering-than-arm-guarantees) first.

You probably don't need it if you want to test or fuzz a program, or if checking the source code is enough for you.

## What's in it

| | |
|---|---|
| **The architecture** | Arm's 64-bit definition, translated into Lean through [Sail](https://github.com/rems-project/sail) |
| **The simple view** | What each instruction does to the registers and memory an ordinary program can see |
| **The proofs between them** | Cover 785 of the 786 instruction forms in our inventory. The exception is scalar floating-point square root |
| **A real chip** | The processor-specific facts for NVIDIA's GB10, the chip in DGX Spark |

## See it work

Here is the proved behavior of `ADD` with an immediate, and the axioms that the proof uses:

```lean
import IsaWitness.Release.Export.FormsStepDataProcImm
open IsaWitness.Release.Export.FormsStepDataProcImm

#check @step_add_data
#print axioms step_add_data
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those are Lean's three standard axioms. Every result we release uses only those three. No step is skipped, and none
relies on an outside solver.

These two commands don't show the conditions of the theorem. It has many, for example that a 64-bit program runs at
user level. They stand in the definitions that its statement uses.

## Try it

You need [`elan`](https://github.com/leanprover/elan), which installs the right version of Lean for you, plus Git,
Python 3.10 or later, 16 GB of memory and about 15 GB of disk.

```sh
git clone https://github.com/CrocSwap/IsaWitness.git
cd IsaWitness
lake build
```

The first build takes about 45 minutes on a 20-core machine, and longer on fewer cores. After that, only what
changed is rebuilt. [Building and checking](docs/BUILDING.md) has the details.

## What you still have to trust

A proof is only as good as what it starts from. Here, that is:

- **Lean's proof checker**, and the three axioms above.
- **The translated architecture.** It covers Armv9.4-A, taken from the public Sail version of Arm's specification, with a
  few corrections of our own. The sources and the steps to regenerate it are in [`model/sources`](model/sources).
- **The chip.** We assume the silicon follows the architecture, and we rely on measured facts about GB10's memory layout.

The [trust base](docs/TRUST-BASE.md) covers the axioms, the model and how we tested it. The sources for the chip data,
and their gaps, are in the [GB10 evidence](docs/chip/GB10-EVIDENCE.md). Some named assumptions are in
[`premises.tsv`](premises.tsv). Together these are not a complete list. Each theorem also states its own conditions.

## The bigger picture

IsaWitness is the bottom layer of a stack of three projects. It covers the processor: what each instruction does. The
other two build on it, one for what the operating system may do to a running program, and one for proofs about complete
compiled programs. You can find them at [github.com/CrocSwap](https://github.com/CrocSwap).

You can use IsaWitness on its own.

## License

Our code is under [Apache 2.0](LICENSE). The Arm model and the Lean runtime for Sail come from other projects and keep
their own terms; see [NOTICE](NOTICE).

Arm is a registered trademark of Arm Limited (or its subsidiaries or affiliates) in the US and/or elsewhere. NVIDIA and
DGX Spark are trademarks of NVIDIA Corporation. IsaWitness is an independent project and is not sponsored, endorsed or
certified by either company.
