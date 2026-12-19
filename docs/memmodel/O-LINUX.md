# Linux trace atomicity

The single-agent result in `IsaWitness.Release.Export.MemModelC2` assumes
that each covered execution in scope has sequential memory. The memory model
alone does not establish that premise. Interrupts, kernel updates and writes
from other agents can affect the bytes observed by successive cycles.

For a deployment, account for each writer and justify both the link between
successive memory states and the atomicity of each intervening step. The hardware
campaign in [the C2 ledger](GB10-C2-LEDGER.md) supplies separate evidence about
the memory model. The run-level obligation remains open here.

The original D1710 design discussion is preserved at this path in commit
`7491de19b`. See the downstream run contract for the current obligations.
