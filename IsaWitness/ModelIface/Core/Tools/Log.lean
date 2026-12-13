/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
-- Diagnostic files of the Kit tools. Nothing is written unless the environment variable `PILOT_LOG_DIR`
-- names a directory; files then go there (by their base name), never into the source tree.
public import Lean
public section
noncomputable section
meta section
namespace IsaWitness.Std.Kit.Pilot.Log

/-- Where a diagnostic file named like `path` goes, if diagnostics are enabled. -/
def target (path : System.FilePath) : IO (Option System.FilePath) := do
  match ← IO.getEnv "PILOT_LOG_DIR" with
  | some dir =>
    IO.FS.createDirAll dir
    return some (System.FilePath.mk dir / (path.fileName.getD "pilot.txt"))
  | none => return none

/-- Write a diagnostic file (no-op unless `PILOT_LOG_DIR` is set). -/
def writeFile (path : System.FilePath) (text : String) : IO Unit := do
  if let some p ← target path then
    try IO.FS.writeFile p text catch _ => pure ()

/-- Append to a diagnostic file (no-op unless `PILOT_LOG_DIR` is set). -/
def append (path : System.FilePath) (f : IO.FS.Handle → IO Unit) : IO Unit := do
  if let some p ← target path then
    try IO.FS.withFile p .append f catch _ => pure ()

end IsaWitness.Std.Kit.Pilot.Log
