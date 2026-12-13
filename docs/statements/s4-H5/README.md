# S4 amendment H5 (on top of D808): `hnoRes`, the PC translation has no residual choice

Found by cycle-design and verified by l4-fidelity. It fixes a path on which `s4_fetchInstr_stmt` (as
amended by D808) is FALSE:

* Spec (Arch/Interface/Translate/Spec.lean:364-384): `afWould := c.ha && !dn.testBit 10`. On a
  permission (or alignment) fault, `faultAlts` lists a faulting alternative without an update and one
  carrying the AF `leafUpdate`, with residual `afUpdateOnFault`.
* Model (ArmFull/Fn/M0604.lean, AArch64_S1Translate, around line 634): if `walkparams.ha = 1` it calls
  `AArch64_SettingAccessFlagPermitted fault` (M0120:166-175), which on Fault_Permission/Alignment is
  `ConstrainUnpredictableBool Unpredictable_AFUPDATE`, an oracle draw. If that draw is true, descriptor
  bit 10 is set and written before the abort.
* Nothing pins hardware AF off: GB10Data has `FEAT_HAFDBS = some true`, RefConfigR1 has FEAT_HAFDBS
  true, and no Cycle/Base/UserView clause constrains TCR.HA.
* So for a cycle start whose choice state picks the AF update, `__FetchInstr` ends in `.error
  ExceptionTaken` with `t.mem` changed. `ExceptionOutcomeFrom fetchEntryFp` needs the Receipt's
  `t.mem = s.mem`, so `FetchOutcome.exc` fails, `.ok` cannot apply, and conjunct 2 fails too.

Amendment: `(hnoRes : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
s.regs._PC).residuals = [])` right after `hil`. This is the text of the signed S3 Hyp `noResidual`.

Files: `s4-H5.diff` (hunks for `IsaWitness/Cycle/Interface/S4.lean` and the current signed text
`docs/statements/s4-D808/amended/SignedProps.lean.txt`; both apply byte-exactly),
`amended/SignedProps.lean.txt` (that text with the diff applied; the SIGNED-REFSET row is repointed
here).
