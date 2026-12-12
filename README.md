![IsaWitness wordmark with gold circuit traces branching from a green silicon die](docs/assets/isawitness-banner.jpg)

**Prove things about Arm machine code against the real architecture, without carrying the whole architecture in every proof.**

## What this is

When you prove something about a compiled program, such as "this function never writes outside its buffer" or "this
routine returns the right answer", the proof is only as good as the model of the processor it runs on. Simple models
are easy to reason about but leave things out: address translation, exceptions, system registers, the odd corners of
the instruction set. Full models leave nothing out, but they are so large that reasoning about real programs in them is
impractical.

IsaWitness bridges the two. It contains:

- **The full Arm architecture, in Lean.** This is a model of the 64-bit Arm architecture derived (via the
  [Sail](https://github.com/rems-project/sail) toolchain) from Arm's own machine-readable specification. It is not a
  hand-written approximation.
- **A user's-eye view of the machine.** This is a much smaller description of what one instruction does to the
  registers and memory a user program can see.
- **A machine-checked proof connecting them.** It shows that, under clearly listed conditions, each user-mode instruction
  on the full architecture does exactly what the user's-eye view says. So you reason about the small model, and your
  result still holds on the real one.
- **A real chip.** The proof's conditions are about how the processor and its firmware are configured. For one concrete
  chip, NVIDIA's GB10 (the processor in DGX Spark), the chip layer discharges the chip-side conditions, backed by
  measurements taken on the hardware.

Everything is checked by Lean's kernel. Nothing is admitted with `sorry`, and no external solvers are trusted.

## Who it's for

- People **verifying compiled code**, such as cryptography, parsers and runtimes, who want their proofs to rest on the
  actual architecture instead of a simplified stand-in.
- People **building verification tools** for Arm who need a trustworthy semantics to target.
- People **curious about the Arm architecture** who want a precise, executable, searchable reference for what
  instructions really do.

## Where it stands

This is a research preview. The proof covers user-mode (EL0) execution of the instruction forms in its inventory, on a
single core. It holds under a list of named conditions that the chip, the firmware and the operating system must meet.
Some of these are proved for GB10. Others remain stated assumptions. Each one is listed, with its evidence, in the
release card (`IsaWitness/Chip/GB10/L1ExceptionEntry.lean`), so you can see exactly what is assumed and what is proved.

Coming next, developed in a companion project: modelling the operating system's side (what the kernel does on a system
call), and end-to-end proofs about whole programs built on this layer.

## Getting ramped up

1. **Build it.** With Lean installed (version in `lean-toolchain`):

   ```sh
   ./scripts/fetch-lean-sail   # optional: the pinned Sail runtime is committed; this re-fetches and verifies it
   lake build
   ```

   A first build compiles a large model and takes a while. Later builds are incremental.
2. **Read the headline results.**
   - `IsaWitness/Std/Release/`: the statement of the per-instruction result and its conditions, kept separate from the
     proofs.
   - `IsaWitness/Chip/GB10/ReleaseDischarge.lean`: `gb10_discharges_release_L1`, the GB10 discharge.
   - `IsaWitness/Chip/GB10/L1ExceptionEntry.lean`: the release card, which lists every condition and its evidence.
3. **Understand the layout.** The code is layered from the bottom up. Each layer only uses the ones below it, and each
   layer has a README:
   - `Base`: basic definitions.
   - `Model`: the Arm architecture.
   - `Kit` and `Arch`: reusable facts about the architecture.
   - `Forms`: per-instruction specifications.
   - `UserView`: the user's-eye view.
   - `Cycle`: the per-instruction proof.
   - `Release`: the statement as published.
   - `Chip`: GB10.
4. **Look up an instruction.** `IsaWitness/Std/Forms/` has one specification per instruction form, organized by
   instruction class.

## History

Earlier releases of IsaWitness published the Sail-derived model by itself, with cross-validation against Isla. That
history is preserved at the tag
[`archive/isawitness-old-20261211`](https://github.com/CrocSwap/IsaWitness/tree/archive/isawitness-old-20261211). This
repository is a fresh start built around the per-instruction proof.

## Related work

IsaWitness builds on and sits alongside other work on machine-code verification:
[Sail](https://github.com/rems-project/sail),
[Islaris](https://www.cl.cam.ac.uk/~jp622/islaris.pdf),
[LNSym](https://github.com/leanprover/LNSym) and
[s2n-bignum](https://github.com/awslabs/s2n-bignum).
Its focus is the full Sail-derived architecture in Lean, connected by proof to a user-level view, and discharged for a
real chip.

## License and trademarks

Apache-2.0 covers first-party material, with copyright held by Crocodile Labs Inc. Third-party terms apply separately.
Upstream runtime permissions remain open. [License](LICENSE) · [Notice](NOTICE) ·
[Upstream licensing inquiry](https://github.com/rems-project/lean-sail/issues/24)

Arm is a registered trademark of Arm Limited (or its subsidiaries or affiliates) in the US and/or elsewhere. NVIDIA and
DGX Spark are trademarks of NVIDIA Corporation. IsaWitness is an independent project. `ArmCert` and `ArmFull` are
technical identifiers in the Lean source. Neither identifier denotes Arm sponsorship, endorsement or certification.
