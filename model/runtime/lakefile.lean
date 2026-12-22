/- SPDX-License-Identifier: Apache-2.0 -/
import Lake
open Lake DSL

package IsaWitnessRuntime

private def prepare (root : System.FilePath) (args : Array String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := "python3"
    args := #["-I", (root / "tools" / "fetch-lean-sail.py").toString] ++ args
  }
  unless result.exitCode == 0 do
    throw <| IO.userError result.stderr

-- Lake reads module headers before it builds a library's needs. A fresh
-- workspace therefore needs the source files during config elaboration.
private def bootstrap : Unit := run_io prepare (__dir__ / ".." / "..") #[]

-- Cached configurations skip elaboration. Verify every Sail build as well.
target verifyRuntime pkg : Unit := do
  prepare (pkg.dir / ".." / "..") #["--verify-only"]
  return Job.nil
