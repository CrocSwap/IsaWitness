/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.ApiV2357S
public import IsaWitness.Chip.GB10.D368WordSat
import all IsaWitness.Std.Cycle.Proof.S3Word357Defs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeWords
import all IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

/-!
# D368 controls: the structural release bundle and the trampoline words

* `l1CycleStartPremises357S_sat`: the structural release bundle together with `CfgScope` is inhabited on GB10 (from
  `s3Hyp_cfgScope_word357_sat`).
* Trampoline words (pipeline's TrampolineCode target): `MOV X8, #139` = `MOVZ X8, #139` = 0xD2801168 and `SVC #0` =
  0xD4000001. The encodings are checked against the form encodings (`matchesForm`, the classifier's test) and by their fields; both satisfy `WordOK357S`.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Chip.GB10.D368ReleaseSat
set_option autoImplicit false

public section

/-- **Non-vacuity**: the structural release bundle with the configuration scope. -/
theorem l1CycleStartPremises357S_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      L1CycleStartPremises357S inv s c acc ∧ CfgScope s := by
  obtain ⟨inv, s, c, acc, h, hc, hw⟩ := D368WordSat.s3Hyp_cfgScope_word357_sat
  exact ⟨inv, s, c, acc, L1CycleStartPremises357S.ofS3Hyp h hw, hc⟩

/-- `MOVZ X8, #139` (`MOV X8, #139`): MOVZ, 64-bit, `hw = 0`, `imm16 = 139`, `Rd = 8`. -/
theorem movX8_139_matches :
    matchesForm .«movz_aarch64_instrs_integer_ins_ext_insert_movewide» 0xD2801168#32 = true := by
  decide +kernel

theorem movX8_139_fields :
    (0xD2801168#32 : BitVec 32).extractLsb' 31 1 = 1#1 ∧ (0xD2801168#32 : BitVec 32).extractLsb' 21 2 = 0#2 ∧
      (0xD2801168#32 : BitVec 32).extractLsb' 5 16 = 139#16 ∧ (0xD2801168#32 : BitVec 32).extractLsb' 0 5 = 8#5 := by
  decide

/-- `SVC #0`: `imm16 = 0`. -/
theorem svc0_matches :
    matchesForm .«svc_aarch64_instrs_system_exceptions_runtime_svc» 0xD4000001#32 = true := by
  decide +kernel

theorem svc0_fields : (0xD4000001#32 : BitVec 32).extractLsb' 5 16 = 0#16 := by decide

theorem movX8_139_wordOK : WordOK357S 0xD2801168#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

theorem svc0_wordOK : WordOK357S 0xD4000001#32 := by
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

end

end IsaWitness.Chip.GB10.D368ReleaseSat
