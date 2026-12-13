### (1) S5 `EndOfInstructionPost.btypeUpdate`
```diff
-    (Register.__ThisInstrEnc.get s.regs = .__A64) →
+    ((Register.__ThisInstr.get s.regs).extractLsb' 12 20 ≠ 0b11010110100111110000#20) →
```

### (2) S6 (and S4's `FetchOutcome.exc` / fault conjunct, which share it): `ExceptionOutcome` FAR guard
```diff
-    (cls.writesFar = true → t.regs.bank_BitVec_64 (farOf el) = rec.vaddress)
+    (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) = rec.vaddress)
```

### (3) S4 `s4_fetchInstr`: synchronous-entry configuration premise
```diff
+    (syncCfg : UserView.CycleSynchronousEntryConfig s.regs)
```

### (4) S3 V2 `S3HypBase.mte4PAuth2` (decision 133, ratified by D583): field added
```diff
+  /-- AMENDMENT (decision 133): excludes the configuration where the Arm model asserts (AddPAC/Auth with
+  EffectiveMTX = 1 and no PAuth2): MTX with no enhanced PAC is unsupported by the model. EffectiveMTX = 1 needs
+  FEAT_MTE4, and HaveEnhancedPAC2 is FEAT_PAuth2, so this field removes both asserts (sail 21805 and 21665). -/
+  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
```

### (5) D590: `SubFootprints` without the proof field `sve_keeps_v`; `entrySub` data only
```diff
structure SubFootprints where   (sve/brbe/spe unchanged)
-  /-- The low 128 bits of every Z register (the AArch64 V registers) are kept by `MaybeZeroSVEUppers`. -/
-  sve_keeps_v : ∀ (el : BitVec 2) (s t : State), MaybeZeroSVEUppers el s = .ok () t →
-    ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
@[expose] def entrySub : SubFootprints where   (sve/brbe/spe unchanged)
-  sve_keeps_v := mz_keeps_v
```
`mz_keeps_v` leaves the set: it becomes a ModelIface theorem (modsys), not signed vocabulary.
