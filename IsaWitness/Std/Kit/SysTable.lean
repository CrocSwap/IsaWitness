/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Single

@[expose] public section

/-!
# Keyed system-register table (v2.5)

The step interpretation of a `SysRow` (an MRS / MSR keyed by its packed selector) and the per-row L1 statement.
When `pre` holds, the access check passes: the program advances the check's draw sites, then moves the value
(MRS: `X[t] := get`, XZR discards; MSR: `put X[t]`, XZR reads 0). Otherwise the program is the opaque call, whose
trapping cases are exception-entry facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std
noncomputable section

/-- The step program of a keyed access. -/
def SysRow.prog (row : SysRow) (t : BitVec 5) : Prog :=
  .test (fun s => row.pre s.regs)
    (.skip row.sites
      (match row.dir with
       | .read => .peek row.get fun v => LdstKit.setX t v .done
       | .write => .peek (Forms.AddSubShift.rd64 t) fun v =>
           .setRegs (fun _ => row.put v) row.writes (fun _ => row.put_frames v) .done))
    (.call (fun _ => .userSys (.keyed row t)) fun _ => .done)

/-- The per-row L1 lemma (one per table row, generated): under `pre` the model run is the row's program. -/
def SysRow.Sound (row : SysRow) : Prop :=
  ∀ (t : BitVec 5) (s : State), row.pre s.regs = true → row.run t s = (row.prog t).run s

end
end IsaWitness.Std
