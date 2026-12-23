# Amendment D3637: memory attributes only in the MAIR register EL0 uses

PROPOSED, NOT SIGNED. This directory has no SHA256SUMS until Doug signs the text.

* Change: `MairEncodingsWellFormed` asks for defined attribute codes in one register, MAIR_EL2 when EL0
  runs in the EL2&0 host regime and MAIR_EL1 otherwise. The signed text asks for them in MAIR_EL1,
  MAIR_EL2 and MAIR_EL3.
* Effect: the condition is weaker. The old text implies the new one, so every state it admitted is still
  admitted. The new text also admits a host whose guests or firmware use other codes.
* Reason: only the named register translates EL0 addresses. In the host regime MAIR_EL1 belongs to
  guests. MAIR_EL3 belongs to firmware.
* Reads: FeatureImpl, SCR_EL3, SCR, HCR_EL2, MAIR_EL1 and MAIR_EL2. HCR_EL2 and SCR are new, MAIR_EL3 is
  gone.
* `host0R` is the value of the model's `ELIsInHost(EL0)`: theorem `Leak.WalkRegime.host0_fst`. It and the
  definitions it uses moved to `Base/Interface/HostRegime.lean` with the same names and bodies.
* Joint witness: `Release.Instruction.Atomic.Synthetic.st` holds 0xF0 in MAIR_EL1, a code that needs
  FEAT_MTE2, which the state does not have (`reservedGuestMair`).

* Lists: `Forms.TwoRun.readyLocs`, the registers `UserReady` reads, gains HCR_EL2 and SCR and loses
  MAIR_EL3.

Files: `d3637-mair.diff`, for the signed `docs/statements/vocabulary.lean.txt` (not edited) and for the
three frozen modules `Base/Interface/Readiness.lean`, `Base/Interface/Regime.lean` and
`Forms/TwoRun/Ready/Defs.lean`. After the signature: add SHA256SUMS here and the row of the diff in
`docs/statements/SIGNED-REFSET.tsv`. The land check refuses the change until then.
