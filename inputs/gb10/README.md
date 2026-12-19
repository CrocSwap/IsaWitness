# GB10 EL0 register check

On a GB10 host with AArch64 Linux, a C compiler, GNU coreutils and affinity to
all processing elements, run `inputs/gb10/capture/check.sh` at the repository root.
The probe pins itself to each allowed CPU in turn and records the register encoding
and the Linux EL0 result or SIGILL. It checks the entire ordered output against
`capture/expected.sha256` before installing `.lake/host/gb10/id-registers.tsv`.
A failed check leaves any previous verified file intact. Use the exit status to
decide whether the current host matched.

These are emulated EL0 observations. They do not establish physical register values,
firmware settings or the configuration of another machine. The typed L2 profile lives
in `IsaWitness.Chip.Interface.GB10Data` and `IsaWitness.Chip.Interface.GB10`.
The check reproduces only the EL0 input to the profile review. The profile also uses
documented hardware facts and independent premises described in
[the chip evidence notes](../../docs/chip/GB10-EVIDENCE.md).

D2546 retires the old deployment-specific generator, replay logs and host records.
The historical generator index retains their original locations for provenance.
Generate the operating system profile separately from the chip evidence.
