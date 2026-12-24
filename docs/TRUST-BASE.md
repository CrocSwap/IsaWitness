# IsaWitness trust base

Lean checks proofs against the definitions and hypotheses in the imported modules.
Applying a result to hardware also depends on the accuracy of the model, the chip
data and the premises of the specific theorem. Source hashes establish which
definitions were used. They cannot establish agreement with hardware.

## Proof checking

The repository pins Lean 4.35.0 in [lean-toolchain](../lean-toolchain).
Checking a proof relies on the Lean kernel and the toolchain used to run it.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Consult the Lean statements for the premises required by a particular claim.

## Model v10

[REVISION.json](../model/REVISION.json) identifies 1,569 ArmFull modules and
11 Sail runtime modules. It records hashes for the canonical sources and the
regeneration inputs. Its `proof_commit` is null. Use the repository revision
containing the proof to identify the precise proof and model pair.

| Component | Source and local changes |
| --- | --- |
| Arm architecture model | [Upstream inventory](../model/sources/UPSTREAM.json) identifies 22 files from sail-arm `7d058164` (Arm v9.4-A) and ten local inputs. The [patch series](../model/sources/patches/series) includes [patch 012](../model/sources/patches/012-msr-xt-restore.patch). |
| Lean generator | Sail `3df54034` with the [local backend patch](../model/sources/generator/0001-armcert-lean-backend.patch). The [generation script](../model/sources/regen.sh) specifies the invocation and applies the module, syntax and performance post-passes in order. |
| Sail runtime | [Upstream identity](../vendor/lean-sail/UPSTREAM.json) pins lean-sail `c816ea7a`. [Setup](../tools/fetch-lean-sail.py) checks the input hashes and applies [coordinate edits](../vendor/lean-sail/edits.json) to reconstruct eight files in both the raw and build trees. Each tree also tracks BitVec, AbstractReal and AbstractRealRat. Setup checks all eleven files in each tree. |

Model v10 changed `AArch64_SysRegRead` and `AArch64_SysRegWrite` and added
`AArch64_AutoGen_SysRegWriteRestoringXt`. The read restores Xt before raising
an undefined instruction exception for an unavailable event counter. The new
helper restores Xt if the write handler throws. The write updates the clock
divider only after the handler returns.

The v0.18 tag (`39c82dede`) includes the eight runtime files in each tree.
Later revisions reconstruct those files during setup as described above.
A normal build uses the generated Lean checked into the repository and the
verified runtime. Reproducing the translation separately requires the
[generator environment and instructions](../model/sources/README.md).
The translation, local patches and post-passes all matter when interpreting
the Lean definitions as a model of the architecture.

## Scope of the evidence

### Clean regeneration

[The comparison script](../model/sources/check.py) checks regenerated Lean
sources against the canonical hashes. The [v10 acceptance record](../model/sources/ACCEPTANCE.json)
allows no differences. The nested v9 exception for generated comments applies
only to v9. The v0.18 tag recorded no clean regeneration run for v10.
This check tests whether the generator reproduces the sources. It does
not test the model against hardware.

On 22 December 2026, regeneration from a clean checkout of `feb6dced7`
using a cached set of Z3 results reproduced all 1,580 canonical files byte
for byte. No files were missing or extra.

### Translation from Sail to Lean

The [Isla comparison](../tools/isla-tier2/README.md) checks the translation
by comparing Isla’s symbolic execution of the Sail source with execution of
the translated Lean model, one instruction at a time. Profiles A and B use
different initial states.

The [v9 results](../evidence/isla-tier2/RECEIPT.json) cover 3,855 cases per
profile (771 instruction forms with five inputs each). Each profile had zero
mismatches. Of the 51 cases without a direct match, follow-up checks settled
50 under the conditions tested. For 20 of those cases the Lean check sampled
three values for an architecturally unknown fault address. The remaining case,
`477.ones`, exceeded Isla’s signed 128-bit integer range during a multiply-add.

The [v10 comparison](../evidence/isla-tier2/v10/RECEIPT.json) used a separate
executable copy of the Lean model. Each profile again had 3,855 cases and
zero mismatches. Profile A had 2,262 ordinary matches and 1,542 matching
exceptions. Profile B had 2,263 and 1,541 respectively.

Of the other 51 cases per profile, a solver settled 20 symbolic results,
all eight choices agreed in 10 cases with multiple paths, and 20 fault
addresses agreed at the three sampled values. Only `477.ones` remained
unresolved. Isla stopped at the same integer limit. The six main result
files for each profile were byte-identical to their v9 counterparts.

The intermediate Isla file used for this comparison had a different hash
from the one recorded for an earlier v10 build whose file was not kept,
and a repeat build differed from this run only in directory names and
numbered identifiers. The earlier hash difference remains unexplained.

### Hardware comparison

We recorded one run of a signing program on a GB10, one step at a time, and
ran an executable copy of model v10 from each recorded state. Of the
13,766,240 steps, 13,713,443 matched the next recorded state. The other 52,797
(0.4%) were not compared in this replay.

In 12,372 of those, the model raised an exception where the chip went on. Our
replay lacked two things that the chip had: the setting that lets a program
read the timer (6,727 reads of `CNTVCTSS_EL0`), and the chip's secret keys for
signed pointers (5,645 `AUTIASP` instructions, which check such a pointer). We
ran these steps again, with the timer setting and with pointers signed under
the model's own key. All 12,372 then matched, but we did not compare the time
that was read.

The remaining 40,425 steps were never compared:

| Steps | Reason |
| ---: | --- |
| 40,362 | Loads from a page of kernel time data that the recording could not read. |
| 30 | 29 system calls and one read of the processor's ID register. The model enters the kernel there. The recording shows only the state after the kernel's work. |
| 29 | A second record of the same state after each system call, not an instruction. |
| 4 | Calls to small helper functions for atomic operations, which ran without being recorded step by step. |

The 13,713,443 matches include 5,645 `PACIASP` instructions, which sign a
pointer. The signature bits differed there, because the model does not have
the chip's keys. Everything else that we compared was the same.

The comparison covered the general registers, the low 128 bits of the vector
registers, the flags, the program counter and the memory that each instruction
used. It did not cover the `SSBS` bit, page table updates by the processor,
system registers that the program does not read, interrupts, or the order in
which other threads see memory accesses. The page tables and most system
register values in the replay were our own choice for a program under Linux
on a GB10. They were not recorded in this run. The recording and its logs are
not in this repository.

### Known defect: ordering of some atomic instructions

Model v10 gives some atomic instructions more ordering than Arm guarantees. This
matters only when several threads, or a thread and something else such as the
kernel or a device, use the same memory at the same time.

Arm has atomic instructions that order memory accesses in one direction only.
`SWPA`, `LDADDA` and `CASA` have acquire ordering. `SWPL`, `LDADDL` and `CASL`
have release ordering. For each of them, our model records both: the read as
acquire and the write as release. We saw this when we ran these instructions
in an executable copy of the model.

To see whether your program is affected, disassemble it together with
everything that it links. The families are `SWP`, `CAS`, `CASP`, `LDADD`,
`LDCLR`, `LDEOR`, `LDSET`, `LDSMAX`, `LDSMIN`, `LDUMAX` and `LDUMIN`, and
`STADD`, `STCLR` and so on. A name is affected if a single `A` or `L` follows
the family name, as in `SWPA`, `CASPL`, `LDCLRA` or `STADDL`. A `B` or `H` for
the size can follow, as in `SWPLB`. With `AL`, both orderings are right, except
when the instruction throws the value away (see below). The names without `A`
or `L`, and `LDAR`, `STLR`, `LDAPR` and `LDAXR`, are recorded rightly.

`SWPA` and `LDADDA` are an exception when they throw the value they read away
(register `WZR` or `XZR`). There the model rightly records neither. For `SWPAL`
and `LDADDAL` that throw it away, only release would be right, but the model
records both.

Two more cases are related. `LDLAR` and `STLLR` are recorded like `LDAR` and
`STLR`, which may also be too strong. And on Arm, an atomic instruction that
throws the value away, such as `STADD` or any other `ST` form of these
instructions, does not count as a read for the barrier `DMB ISHLD`. In our
model it does.

As a result, our memory model forbids some results that Arm allows, as we read
its description. The tool `herd7` agrees with that in small tests. That our
rules forbid them follows from reading the rules, not from a run. A theorem
about several threads that assumes that the chip follows our memory model does
not cover programs with these instructions, because the assumption can be
false for them. A program can contain them without naming them: the C library
on our GB10 (glibc 2.39) uses some of them.

Two things are not affected. What one of these instructions calculates from
the value it read, and what it writes, do not depend on the recorded ordering.
With several threads, however, the ordering can decide which value it may
read. And for a single thread that is alone in using its memory, the recorded
ordering does not change which results the memory model allows.

The defect is not repaired yet. The tests in [docs/memmodel](memmodel) could
not show it. They compare our rules and the chip with the tool `herd7`, and
do not test how our model turns an instruction into memory events.

These checks cover the cases tested. They do not prove correspondence with
the Arm specification or hardware. [Historical documents](historical/README.md)
describe earlier versions.
