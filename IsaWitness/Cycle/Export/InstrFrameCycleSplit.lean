/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrameSplit
/-!
# The frame of an S3 `.instr` cycle with a split call-site precondition (Doug D1746; M1a P5-6a)

Exports `InstrFrame.cycle_agree_split`: the cycle frame on `ls` under `FormAvoidsOk Scall Pcall`
over a program frame list `als ⊇ ls`, where `Pcall` holds at each reach's executing state and the
call-site scope `Scall` comes from the run scopes. New modules only.
-/
