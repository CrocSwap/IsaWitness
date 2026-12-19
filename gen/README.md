# Generator sources

The active rows of [GENERATORS.tsv](GENERATORS.tsv) identify the commands run
during admission. Each command reads the tracked inputs and writes its output
under `RW_GEN_OUT` for byte comparison.

Archived rows retain their original paths as historical provenance. The full
pre-migration generator inventory is available at commit `7491de19b`.
Only active rows describe the current build.
