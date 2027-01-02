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

## Model v13

[REVISION.json](../model/REVISION.json) identifies 1,569 ArmFull modules and
9 Sail runtime modules. It records hashes for the canonical sources and the
regeneration inputs. Its `proof_commit` is null. Use the repository revision
containing the proof to identify the precise proof and model pair.

| Component | Source and local changes |
| --- | --- |
| Arm architecture model | [Upstream inventory](../model/sources/UPSTREAM.json) identifies 22 files from sail-arm `7d058164` (Arm v9.4-A) and ten local inputs. The [patch series](../model/sources/patches/series) includes [patch 012](../model/sources/patches/012-msr-xt-restore.patch) (v10), patches [013](../model/sources/patches/013-gb10-cache-and-fp-trap-answers.patch), [014](../model/sources/patches/014-gb10-dc-cvau-answer.patch) and [015](../model/sources/patches/015-gb10-fpcr-len-stride.patch) (v11), patches [016](../model/sources/patches/016-atomic-acquire-release-apart.patch), [017](../model/sources/patches/017-cas-zero-register-no-acquire.patch), [018](../model/sources/patches/018-ldiapp-acquire-pc.patch) and [019](../model/sources/patches/019-atomic-result-thrown-away.patch) (v12), and [patch 020](../model/sources/patches/020-nontemporal-read.patch) (v13). |
| Lean generator | Sail `3df54034` with the [local backend patch](../model/sources/generator/0001-armcert-lean-backend.patch), a [second patch](../model/sources/generator/0002-fixed-choice-sites.patch) for the choice in patch 015 and a [third patch](../model/sources/generator/0003-atomic-variety-without-result.patch) for patch 019. The [generation script](../model/sources/regen.sh) specifies the invocation and applies the module, syntax, performance and choice-number post-passes in order. |
| Sail runtime | Nine files in [`vendor/sail-runtime`](../vendor/sail-runtime/README.md). Six are adapted from the main Sail repository at `446fb477`, one keeps a single declaration of its `BitVec.lean`, and two are our own. [PROVENANCE.tsv](../vendor/sail-runtime/PROVENANCE.tsv) lists every declaration. The runtime is not generated, and no post-pass touches it. |

Model v10 changed `AArch64_SysRegRead` and `AArch64_SysRegWrite` and added
`AArch64_AutoGen_SysRegWriteRestoringXt`. The read restores Xt before raising
an undefined instruction exception for an unavailable event counter. The new
helper restores Xt if the write handler throws. The write updates the clock
divider only after the handler returns.

Model v11 changes ten answers to choices that Arm leaves to the maker of a core.
They now agree with what we measured on a GB10 ([Part 4 of the chip
evidence](chip/GB10-EVIDENCE.md)). `IC IVAU` by a program on a page that it may
execute but not read raises a fault. The trap enable bits of FPCR read as 0, and
a floating-point exception only sets its flag in FPSR. `DC CVAU` by a program
raises no fault if the field LoUU of CLIDR_EL1 is 0. Another Arm core can answer
differently, and then the model does not describe it in these points. In addition,
each read of FPCR by a program gives the fields LEN and STRIDE either as written
or as 0, because the two core types of a GB10 differ and Linux can move a
program between them. The model keeps bit 13 of FPCR (EBF) and bits 28 to 31 of
FPSR when a program writes them. Both core types of the GB10 drop bit 13. A
Cortex-A725 also drops the four bits of FPSR; a Cortex-X925 keeps them
(measured). So a program that sets one of these bits and reads the register back
can get another value on the chip than in the model.

One value that Arm leaves open, `iesb_req` in `__TopLevel`, is the same in
every step of one run of our model. It matters only when a pending SError
interrupt is taken. A theorem for all choices covers both values, but not a run
in which the value changes from step to step.

`ST64BV` and `ST64BV0` always report success in our model. Arm gives a status
with all bits set if the memory does not support them.

Model v12 changes only two things: the memory ordering that some instructions
carry, and what the record of a memory access says. An atomic instruction now
has acquire on its read and release on its write, each only if its name says
so. `CASA` and `CASAL`, their byte and halfword forms and the `RCW` forms for
one register have no acquire if the first register is `WZR` or `XZR`; the forms
for a pair have no such exception. `LDIAPP` has the weaker ordering of `LDAPR`.
The record of an access now also says whether an atomic instruction throws its
result away, that is, whether the register for its result is `WZR` or `XZR`
(for a pair: one of the two). A load barrier (`DMB ISHLD`, `DSB ISHLD`) does
not order the read of such an instruction before what follows. Arm says the
same, except for one case where its manual is silent: see [Less ordering than
Arm](#less-ordering-than-arm). By the text of the four patches, what an
instruction calculates, reads and writes is the same as in v11. We have no
proof of that for whole instructions.

Model v13 changes how the record of memory accesses names some loads. The loads
with a non-temporal hint, `LDNP` and `LDNT1`, have kinds of their own there
now. This concerns reads only: a store with the hint keeps its kind. By the
text of the patch, what an instruction calculates, reads and writes is the same
as in v12. We have no proof of that for whole instructions.

With v13 three rules of our memory model changed. They follow Arm's manual (DDI
0487, issue N.a) as we read it:

- Two reads of the same byte by one thread no longer keep their order by
  themselves if one of them comes from an SVE load, an SME load, or an ordinary
  vector load in streaming mode. The same holds if the later write that would
  show their order comes from an SVE or SME store. Arm's numbered rule names
  only loads, but a note beside it (B2.3.7) names stores, too. We take the
  reading that promises less. An ordinary vector store in streaming mode is not
  left out, only the loads are.
- If the address of an SVE vector load depends on what an earlier SVE vector
  load has read, the two reads no longer keep their order for that reason.
- The same holds if the later one is a load with a non-temporal hint, whatever
  the earlier read was.

Two AI agents compared these rules with the manual. One had seen our rules. In
the loads that it covered it found no order that we keep and Arm does not
promise. It pointed to the note on stores, and we changed that rule afterwards.
The other had not seen our rules. From the parts of the manual that we gave it,
it first wrote down 404 expected answers, 19 of them marked as unsure. Our
rules gave the same 404. None of them asks about the rule on stores: that one
was read by one more agent and tried in small examples of our own. We told the
rules by hand which kind each access has, so this does not test how our model
sorts real instructions. It tests our reading against another reading, not
against a chip. `LDTNP`, a newer load with this hint, is not in our model at
all. What is still wrong stands under [Known
defect](#known-defect-more-ordering-than-arm-guarantees).

The versions up to v0.31 built the runtime from files of
`rems-project/lean-sail`. This one does not use them.
A normal build uses only files in the repository. Reproducing the translation separately requires the
[generator environment and instructions](../model/sources/README.md).
The translation, local patches and post-passes all matter when interpreting
the Lean definitions as a model of the architecture.

## Scope of the evidence

### Clean regeneration

[The comparison script](../model/sources/check.py) checks regenerated Lean
sources against the canonical hashes. The [acceptance
record](../model/sources/ACCEPTANCE.json) of v13 allows no differences, and
neither do the records of v12, v11 and v10 inside it. The nested v9 exception
for generated comments applies only to v9. The v0.18 tag recorded no clean
regeneration run for v10. This check tests whether the generator reproduces the
sources. It does not test the model against hardware.

On 22 December 2026, regeneration from a clean checkout of `feb6dced7` using a
cached set of Z3 results reproduced all 1,580 canonical files byte for byte. No
files were missing or extra. That was model v10. On 27 December 2026 the same
was done for model v11, from a clean copy of `46f546499`: all 1,580 files were
the same. On 30 December 2026 the generator gave model v12 again: its 1,569
files were the same byte for byte. The nine files of the runtime are not
generated. Their hashes were right, too. On 31 December 2026 we repeated this
with v13 on a rented Arm machine, with the same result.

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

The intermediate Isla file used for this comparison had a different hash from
the one recorded for an earlier v10 build whose file was not kept, and a repeat
build differed from this run only in directory names and numbered identifiers.
The earlier hash difference remains unexplained. On 27 December 2026 we
repeated this comparison with v11: again 3,855 cases per profile and zero
mismatches, and again only `477.ones` remained unresolved. In the usual cases
of this comparison the old and the new answers give the same results, so it
doesn't test the changes. All these runs used the runtime library that came
before the present one. When we replaced it in v0.32, the script for the Lean
half of this comparison stopped with an error, and we noticed it only on 30
December 2026. We repaired the script. On 31 December 2026 we repeated the
comparison with v12 and the new library, with the same result
([record](../evidence/isla-tier2/v12/RECEIPT.json)): 3,855 cases per profile,
zero mismatches, and only `477.ones` unresolved. Of the 771 instruction forms
in it, 33 are atomic instructions. But the comparison runs with every processor
feature outside a base set switched off, and these instructions are among them:
in all their cases our model only reports an undefined instruction, and Isla
ends in an exception, too. So it says nothing about atomic instructions, and it
doesn't test the changes of v12. On 31 December 2026 we repeated this with v13,
with the same result ([record](../evidence/isla-tier2/v13/RECEIPT.json)). It
doesn't test the changes of v13.

### Hardware comparison

We recorded one run of a signing program on a GB10, one step at a time, and ran
an executable copy of model v10 from each recorded state. Of the 13,766,240
steps, 13,713,443 matched the next recorded state. The other 52,797 (0.4%) were
not compared in this replay. On 27 December 2026 we repeated the replay with v11
on the same recording, with the same result: 13,713,443 steps matched, and the
same 52,797 were not compared. The recording contains no `IC IVAU`, no `DC CVAU`
and no read or write of FPCR, so this replay doesn't test the changes either.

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

On 30 December 2026 we repeated the replay with v12 and the new runtime
library. The result was the same, step by step: 13,707,798 steps compared, no
mismatch, 58,442 not compared. Here the 5,645 `PACIASP` instructions count as
not compared. The numbers for v10 and v11 above count them as matched. The
replay has one thread and compares values, not ordering, so it doesn't test the
changes of v12. It shows only that the instructions in it still give the same
values. Among these are 5,647 `CAS`, all of them successful, and 61 other
atomic instructions. It contains no `CASP` and no `LDIAPP`. On 31 December 2026
we repeated this with v13, with the same result. It doesn't test the changes of
v13.

The comparison covered the general registers, the low 128 bits of the vector
registers, the flags, the program counter and the memory that each instruction
used. It did not cover the `SSBS` bit, page table updates by the processor,
system registers that the program does not read, interrupts, or the order in
which other threads see memory accesses. The page tables and most system
register values in the replay were our own choice for a program under Linux
on a GB10. They were not recorded in this run. The recording and its logs are
not in this repository.

On 27 December 2026 we tested the changes of v11 themselves: an executable copy
of model v11 gave what we had measured on the GB10 in all 42 comparisons, not
counting bit 13 of FPCR (see [Model v13](#model-v13)). Model v10 differed in 17
of them. In 18 of the 42 the instruction is one that v11 does not change, as a
control. Two of the ten answers have no case in this test, because no program
can see them in the model: one counts only when a trap is switched on, the
other decides a bit of a register that programs may not read. Also not tested:
`IC IVAU` on a page that a hypervisor or a second kind of access right forbids,
bits 28 to 31 of FPSR, and that two reads of FPCR in a row can give different
values (this is proved in Lean). For this test we set the register CLIDR_EL1 in
the model ourselves (LoUU 0, LoC 3). We have not measured it. With model v12
and the new runtime library the test gave the same on 30 December 2026. It uses
none of the instructions that v12 changes. On 31 December 2026 we repeated this
with v13, with the same result. It doesn't test the changes of v13. The
recording of the replay contains no atomic instruction that throws its result
away, either. So neither test shows whether the model records such an
instruction rightly. That rests on our reading of Arm's manual. The test is not
in this repository.

### System calls: only `svc`

If one cycle of a program at EL0 ends in a synchronous entry with exception class 21, the class of a system call
from AArch64 code, the cycle fetched an `svc` word. The theorem is `svcWord_of_class21` in
[`SvcOnly.lean`](../IsaWitness/Release/Export/SvcOnly.lean). It speaks of one cycle, not of a run, and of the
instructions in our inventory. It has four conditions on the state at the start of the cycle. Each is a name for many
single ones, together about a hundred, counted by hand:

- `S3HypFullG`: the program runs at EL0 in AArch64 state, the settings that the kernel keeps are in place, the
  inventory covers the fetched word, and there is memory behind each address that the page tables map.
- `CfgScope`: five settings for debug, profiling and permission features have the values that we assume for Linux on
  GB10.
- `WitnessedRetry`: if the model decodes the word a second time, the inventory covers that form, too. For the full
  inventory this is proved (`Faults.fullRetry`).
- `S3RunScope`: each step of the instruction stays in the scope that we have proved. This leaves out, for example,
  system registers that Arm lets each maker define.

Three things in them are easy to miss. The processor must have the features that we assume, and must not have certain
others. The program must not be able to write its own page tables. And `LDXP` and `LDAXP` with the same 64-bit register
twice are left out: Arm allows three results there. Our model gives two of them; instead of the third, an unknown
value, it stops with an error.

For each of three instructions (`svc`, `mov`, `ldr`) we have shown a state that meets all four conditions together. We
built these states by hand. Their ID registers, features and vector lengths agree with our record of a GB10 core; other
registers need not.

### Results that Arm leaves open

Arm leaves some results to the processor, and our model then often allows only
some of them. A theorem can be false on a processor that chooses differently,
also for a program with one thread. The ten answers under [Model
v13](#model-v13) are of this kind. These are the others that we know of:

- **Three places where our GB10 differs from our model**, and a program can see
  it: after a load or store that stops with a fault, its own target registers
  and its own bytes in memory; the reserved bits of FPCR and FPSR, where the
  two kinds of cores of the GB10 differ from each other, too; and `CFINV`,
  `AXFLAG` and `XAFLAG` with a reserved bit set in the instruction word, which
  one kind of core runs and our model refuses. Don't rely on what a theorem
  says about these registers, bytes and instructions. Code from compilers
  doesn't do the last one, as far as we know.
- **Misaligned accesses.** If an atomic or exclusive instruction crosses a
  16-byte boundary, Arm lets a processor perform it or report a fault; our
  model always reports a fault. So does our GB10 (measured). The same choice
  exists in two more cases. For a misaligned access to device memory our model
  always reports a fault. For a misaligned atomic on memory that is not
  write-back or not shared it never does; for a misaligned exclusive, acquire
  or release access that is so only on write-back memory that is not shared.
- **`LDXP` and `LDAXP` with the same 32-bit register twice.** One of the
  results that Arm allows is a read whose value is then unknown. Our model
  makes the value unknown without the read, so it can miss a fault there. Our
  GB10 always gives an undefined instruction, which our model has, too.
- **Atomic instructions on 128 bits with the same register twice** (`LDCLRP`,
  `LDSETP`, `SWPP` and their `RCW` forms). Arm lets a processor report an
  undefined instruction, do nothing, or give an unknown value. Our model has
  none of these choices. Our GB10 doesn't have these instructions.
- **First-fault and non-fault loads of SVE.** Arm lets a processor mark an
  element as not loaded although it was loaded, and leave the loaded value in
  the register. For the first such element our model then has only zero or the
  old value. We haven't tested whether a processor does this.
- **`CPY` and `SET`.** If one of the instructions of such a copy has nothing to
  do itself while the copy isn't finished, Arm lets the processor skip a check.
  Our model makes it and can report an exception. And with the alignment check
  switched on (Linux leaves it off), our model can report an alignment fault
  where Arm has none. Our GB10 doesn't have these instructions.
- **All others.** Our model gives one fixed answer to many other choices of
  this kind. Most concern debugging, counters and the levels above the kernel.
  Beside the ten and what stands above we have measured none of them.

### Known defect: more ordering than Arm guarantees

Our model gives some instructions more ordering than Arm guarantees. This
matters only when several threads, or a thread and something else such as the
kernel or a device, use the same memory at the same time. Three items below are
exceptions: the one on memory types, the one on exclusive instructions, and, in
a program with signal handlers, the one on stores made of several pieces.

Older versions had more of these defects. Model v12 repaired atomic
instructions with only acquire or only release, such as `LDADDA` and `LDADDL`,
some atomic instructions that throw the value away, and `LDIAPP`. Model v13
repaired SVE loads, the loads of SME, ordinary vector loads in streaming mode,
and `LDNP`, as we read Arm's manual. If you use an older version of IsaWitness,
read two lists: the one in its own copy of this file, and the one in the copy
of v0.33. The lists before v0.33 do not name everything. Versions before v0.21
have no list: read the ones in v0.32 and v0.33.

- **A compare-and-swap that fails** (`CAS`, `CASP` and their other forms, and
  `RCW` instructions whose compare or checks fail). Arm allows it to write the
  value that it has just read back to the memory. Our model doesn't record that
  write. The assumptions about the chip that this library offers
  (`ConformsRunMT` and four others) now allow it, as we read Arm's manual. In
  older versions they did not. If you use the model's record in an assumption of
  your own, for example with the definitions whose names begin with `Logged`, you
  are still affected. For `RCW` instructions whose checks fail, Arm's manual
  contradicts itself on what they may write back. We follow the pages of the
  instructions: the value that was read.
- **`LDLAR` and `STLLR`** are recorded like `LDAR` and `STLR`. This is right
  only where no LORegion is switched on: the processor has none, or
  `LORC_EL1.EN` is 0. Elsewhere it is too strong. The Linux versions that we
  looked at (6.14 and 7.0) switch them off on each processor that they start at
  EL2, if the processor says that it has them. An ordinary program can't check
  this.
- **Not settled:** `LDAXP` with two 64-bit registers. Our model orders its two
  halves. We could not decide from Arm's manual whether Arm does. Treat it as
  affected.
- **Exclusive instructions that do not fit together.** If a store-exclusive has
  another address, another size or another number of registers than the
  load-exclusive before it, our model can still treat the two as one atomic
  pair. The same holds if a store-exclusive to another address failed in
  between. Arm leaves it open then whether the store succeeds. With another
  address or another size, it also lets the memory at the places of both
  instructions hold any value. Code that compilers write for atomic operations
  fits together, as far as we know.
- **Memory types.** The events of our memory model do not record how memory is
  mapped: cacheable or not, shareable or not, normal or device memory. If the
  same memory, or memory close beside it, is mapped in two ways that differ in
  this, Arm promises less than our model, even for a single thread: a read may
  miss the thread's own last write. With several threads, or a thread and a
  device, memory that is not write-back, or not shared between all cores, is
  not covered either, even if every core maps it in the same way. An atomic or
  exclusive instruction on such memory may even do nothing, or stop with a
  fault, also in a program with one thread. And a device that does not keep its
  view of memory in step with the cores can miss their writes, and they can
  miss its writes, also in ordinary memory. As far as we know, on Linux this
  comes up mainly with memory that a driver maps.
- **A system call that writes memory of the program.** Some of the assumptions
  about the chip order every such step of the kernel with the steps of all
  threads: `ConformsRunMTA`, `ConformsRunMTB`, `ConformsRunV2B` and `BarRun`
  here, and `ConformsRunMTBarSail` and `ConformsRunV2BOutside` in the library
  for programs that is built on this one (the last one not inside the sections
  that read the kernel's clock page). The same holds for a theorem that takes
  one of the properties behind them directly; their names begin with
  `BlocksAt`. So the call works like a full barrier for every thread, also for
  memory that the kernel doesn't touch. The same holds for every other step
  that is no instruction of a thread of the program. Our model calls it a step
  of the environment, for example when the kernel updates its clock page. Two
  of these assumptions, `ConformsRunV2B` and `ConformsRunV2BOutside`, are about
  programs with one thread. If you describe the writes of a second thread as
  steps of the environment there, they are ordered in the same way. As we read
  the manual, Arm doesn't promise that. Example: each of two threads writes a
  variable of its own, makes a system call that fills a private buffer, and
  then reads the variable of the other. Both may still read the old value.
  These assumptions exclude it. `ConformsRunMT` and `ConformsRunMTX` do not
  order the steps of the kernel in this way. We have not settled whether a
  program without data races can be affected. Treat it as affected.
  `ConformsRunMT` and `ConformsRunMTX`, too, order too much in one case: when
  a thread reads what the kernel has just written on the same core, for
  example in the thread's own system call. Arm lets the thread see that before
  other threads do; our model treats it like a write of another thread, which
  all see at the same moment. This can matter even if no other thread uses
  these bytes. We think, but have not proved, that it does no harm to a
  program without data races, if each of its results can be explained by
  taking the steps of its threads one after the other.
  `ConformsRunMTB` goes further: it orders the instructions of different
  threads in this way, too, even without a system call. Our GB10 shows results
  that it excludes (the test `SB+stlr+ldapr` in
  [GB10-C2-LEDGER](memmodel/GB10-C2-LEDGER.md)). Don't use it for programs
  whose threads share memory.
- **A store made of several pieces.** In our model each piece is written
  exactly once. Arm allows an interrupt or another exception between the
  pieces, and then the whole instruction runs again. Until it has run to its
  end, Arm lets the bytes of this store hold any value. And if another thread,
  or the signal handler, has written a newer value to one of them in between,
  the repeated store overwrites it. This needs a second thread, another process
  or a device that reads or writes the same bytes without a lock; or a signal
  handler that runs before the store has run to its end (also one that runs
  because the store itself faulted) and uses these bytes; or a program that
  doesn't go back to the store after such a handler. It concerns stores of two
  registers (`STP`; we leave out none, to be safe), of one or more vector
  registers, of SVE and SME, `DC ZVA`, `CPY` and `SET`, and a store of one
  general register that crosses a 16-byte boundary; on a processor without the
  feature FEAT_LSE2, which our GB10 has, also one at any other address that
  isn't a multiple of its size. `memcpy` often uses such stores. A store of one
  general register at a multiple of its size is not affected. All our
  assumptions about the chip have this defect.
- **Rare places.** These need a processor feature or a setting that we did not
  find on our GB10 with Linux, as far as we looked.
  - Accesses to a Guarded Control Stack count as ordinary loads and stores, so
    `DMB` orders them. Arm asks for `GCSB`.
  - If `SCTLR_EL1.nAA` is 1, an `LDAR`, `LDAPR` or `STLR` may cross a 16-byte
    boundary. Our model then orders its bytes among each other. Arm doesn't.
- **Not settled.**
  - Whether `DSB ST` (also as `DSB ISHST`) holds back later loads. Arm's manual
    contradicts itself. Our model says yes, as Arm's formal rules do.
  - Arm's formal rules leave out the loads and stores of SVE and SME, and `CPY`
    and `SET`. It is our assumption that barriers, acquire and release order
    them as they order ordinary ones; that all other threads see such a write
    at the same moment; and that no such write of another thread falls into the
    middle of an atomic instruction. That a thread sees its own earlier writes
    to the same byte follows for them only from a general sentence of the
    manual. Treat these instructions as affected.

This list may not be complete. If your program contains one of these
instructions, also inside a library, it counts as affected. Three items are
different, because the instructions in them are common: the system call, the
store made of several pieces, and the exclusive instructions that do not fit
together. For a store made of several pieces, your program is affected only if,
while one thread writes bytes with such a store, another thread, another
process or a device may read or write them without a lock; or if a signal
handler that runs before the store has run to its end uses them; or if the
program doesn't go back to the store after such a handler. The exclusive
instructions count only in the cases that their item describes; an ordinary
`LDXR` or `STXR` is not affected. For system calls and steps of the
environment, treat it as affected if several threads, or a thread and the
environment, use the same memory, and your theorem uses one of the assumptions
named there. For `ConformsRunMT` and `ConformsRunMTX` the case is narrower:
treat it as affected if it has several threads and one of them reads what the
kernel wrote in its own system call, or while it handled a page fault or an
interrupt. With `ConformsRunMTB`, every program whose threads share memory
counts as affected.

For a program that writes its own code, for example a JIT compiler, one more
assumption can be false: that the processor fetches the bytes that stand in
memory. As we read the manual, Arm promises that only after the program has
cleaned the caches and synchronized, with exceptions for a few instructions.

As a result, our memory model forbids some results that Arm allows, as we read
its manual (DDI 0487, issue N.a; for the failed compare-and-swap, for `LDLAR`
and `STLLR`, for the exclusive instructions, for a thread that reads what its
own system call wrote, for memory that every core maps in the same way, for the
last four items of the list and for the paragraph on code that a program writes
itself, issue M.c). The tool `herd7` agrees with that in small tests of a `CAS`
that fails, of a system call, and of a thread that reads what its own system
call wrote. In tests of `LDAXP` with two 64-bit registers and of `DSB ST` it
forbids the result, as our model does; these two are on the list because Arm's
manual leaves them open. For the other cases we have no such test. That our
rules forbid them follows from reading the rules, not from a run. For the
system call, the store of several pieces and the two rare places we also ran
small examples through a copy of our rules, written for this. That copy is not
our Lean code. A theorem about several threads that assumes that the chip
follows our memory model does not cover programs with these instructions or
mappings in any thread (for the three items named above, see their conditions),
also inside a library, because the assumption can be false for them. In the
three exceptions named at the beginning, and if the environment uses the same
memory (see the item on system calls), a theorem about one thread can be false
for the chip, too. A program can contain them without naming them: the C
library on our GB10 (glibc 2.39) contains `CAS` instructions. For `CAS` this
holds only if you use the model's record directly, see above.

Two things are not affected. What one of these instructions calculates from the
value it read, and what it writes, do not depend on the recorded ordering.
There are three exceptions: exclusive instructions that do not fit together
(there the result of the store-exclusive and the bytes in memory are open), a
store made of several pieces that has not run to its end (there the bytes are
open), and an atomic or exclusive instruction on memory that is not write-back,
or not shared between all cores (it may do nothing or stop with a fault, and
its result is open). (A failed compare-and-swap can only write back the value
that it read.) With several threads, however, the ordering can decide which
value it may read. And for a single thread that is alone in using its memory,
the recorded ordering does not change which results the memory model allows,
with the three exceptions named at the beginning of this section.

This one is not about ordering: our model also runs some instructions that our
GB10 doesn't have: `LDAPR` with post-index, `STLR` with pre-index, `LDAPUR` and
`STLUR` of vector registers, `LDIAPP`, `STILP`, `LDAP1` and `STL1`. They need
the feature FEAT_LRCPC3, and our model doesn't ask for it. On that chip they
are undefined: a program that uses one stops there with an error, whatever a
theorem says. Other checks are missing, too. Among the instructions that the
decoder names, this concerns only features that our GB10 has: FEAT_LRCPC
(`LDAPR`), FEAT_LRCPC2 (`LDAPUR` and `STLUR` of general registers), FEAT_LOR
(`LDLAR`, `STLLR`), FEAT_FP and FEAT_AdvSIMD (most instructions on
floating-point and vector registers). On a processor without one of them our
model runs instructions that are undefined there. And 36 instructions of SME
ask for the wrong feature or for one too few; our GB10 has no SME. For system
registers and system instructions our model mostly doesn't ask for the feature.
For a program on our GB10 this matters in two ways. `GCSSS1`, `GCSSS2` and
`GCSPOPM` do nothing and go on in our model; by Arm's text the chip reports an
undefined instruction. So don't rely on a theorem about a program that runs one
of them. On our GB10 each of them ends the program (measured). And for `SVCR`,
`TPIDR2_EL0`, `AMCG1IDR_EL0`, `GCSPR_EL0` and `GCSPUSHM` the kind of exception
can differ. We found this by comparing our model with Arm's newer text; the
comparison may have missed some.

The tests in [docs/memmodel](memmodel) compare our rules and the chip with the
tool `herd7`. They do not test how our model turns an instruction into memory
events, so they could not show this defect. They do not cover the changes of
v13, either. For an SVE load beside another load of the same byte our rules and
`herd7` differ on purpose: we allow more results. There we follow the manual,
and `herd7` calls its own support for SVE unfinished.

### Less ordering than Arm

Here our model allows, or may allow, more results than Arm. A theorem about
every result still holds on the chip, as far as these points go. A theorem that
some result is possible need not.

- **A load barrier** (`DMB ISHLD`, `DSB ISHLD`) after a `CASP` or one of its
  `RCW` forms, with X30 and XZR as the pair for the result. Only half of the
  result is thrown away then, and the Arm manual does not say what counts. In
  our model the barrier does not order the read of that instruction before what
  follows.
- **An access of several bytes.** Arm makes many accesses in one piece, for
  example every aligned load or store of one general register. Our rules treat
  each byte for itself, so they also allow results in which one thread sees
  only half of such a store, or in which two atomic instructions on the same
  word mix by halves, if at least one of them has neither acquire nor release.
  This makes no theorem about every result false, but some true ones can't be
  proved: for example, what a counter of more than one byte holds that threads
  change with plain atomic additions.
- **An ordinary vector load in streaming mode** with `FEAT_SME_FA64` switched
  on. Arm keeps the order of two reads of the same byte there. Our model does
  not.
- **The loads and stores of SME.** In all three rules we treat them like those
  of SVE. That is our reading; Arm's text does not say it.
- **A write by an SVE store** that would show the order of two reads of the
  same byte, see [Model v13](#model-v13). Arm's rule and the note beside it do
  not say the same.

These checks cover the cases tested. They do not prove correspondence with
the Arm specification or hardware. [Historical documents](historical/README.md)
describe earlier versions.
