# LineCert evidence (P-f, pipeline)

- MedPlant.lean.txt (reviewer-2 MED): a two-successor step where one branch leaves the line. The
  existential run conclusion holds through the good branch (exists_run). The universal one is false
  (not_all), so the hlast of line_all / line_run_all cannot be discharged for it (hlast_fails).
  Elaborates against the LineCert build (all three theorems close).
- ValidateLessThanBit.lean.txt: the CertiFFI-side validation. It needs phasec CertiFFI oleans, so it is
  not built here. lessThanBit StartX/Ready/Inv/siteReg/LdpView are the LineCert definitions by
  Iff.rfl, and the card progress statement is LineCert.progress at its instance.
