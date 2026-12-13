import Gb10LinuxDeploymentV2
import BNamedGB10Peer
import GB10RawIdRegs

/-!
# r4f admission checks (burn-6, 2026-12-03; boss r4f-confirm-20261203 LOW items). ADDITIVE, std3.

Positive theorems about the two r4f clauses. This module changes no statement: nothing on the card / root path
imports it.
* SPE admission (`NoSPEProfilingAt`): a machine with PMBLIMITR_EL1.E = 1, PMSCR_EL1.E0SPE = 1 and PMSCR_EL2.E0HSPE = 1
  FAILS it (`not_noSPEProfilingAt_of_bits`, `speOn_machine_fails`).
* Profile tie (`matchesGB10` via `FeaturesMatchProfile`): a machine whose FeatureImpl says TME = true FAILS it
  (`not_featuresMatchProfile_of_tme`, `not_matchesGB10_of_tme`, `tmeOn_machine_fails`).
* Satisfiability at the FeatureImpl level (`Vector Bool 259`, the array `valueAt` reads): the vector
  `gb10FeatureImplWitness` (each slot = the decided row's value; undecided slots false) satisfies
  `FeaturesMatchProfile` (`featuresMatchProfile_witness`). `Model.from_to` (injective `toModel`) is what makes the
  decided rows consistent.
* Real GB10 values: burn-5's RAW-IDREGS.json (58b7d820; t0-features-idregs-result, FEATURES-IDREGS-RESULT-SHA256SUMS
  5442974c), as `GB10RawIdRegs.rawIdRegsTypeA`, decoded with the Sail model's OWN field getters: ISAR0.TME = 0,
  PFR1.GCS = 0, PFR0.SVE = 1, PFR1.MTE = 1, matching the decided rows TME/GCS false, SVE/MTE true
  (`raw_named_rows_agree`). The other decided rows: burn-5 t0-features-profile-check (31721d02), 0 mismatches on all
  20 CPUs (an executable Arm-ARM field decoder, NOT a Lean proof).
* Admission list: `gb10_r4f_admissions_discharged` lists the plain launch's admissions INCLUDING `noSPEProfiling`
  (which lives in BNamedGB10Peer's local `GB10WindowAdmissions`, not in V2's `LaunchConfiguration`).
-/

namespace ArmCertV1.Family.V16.R4fAdmissionChecks
open Sail ArmFull ArmFull.Functions ArmCertV1.L1.UserStep
open ArmCertV1.Deployment.GB10LinuxV2

open ArmCert.Profile.Registry.Ra740f81be2028b1deb84f22cd3cace968c906e6a04c68ce7e2ef681377783795.Model (toModel fromModel from_to)

/-- `m` with its register file replaced. -/
def withRegs (m : Machine) (r : Regs) : Machine := { m with regs := r }

/-! ## SPE admission: the enable bits on fail it -/

theorem not_noSPEProfilingAt_of_bits (m : Machine)
    (hE : (Register.PMBLIMITR_EL1.get m.regs)[0] = true)
    (h1 : (Register.PMSCR_EL1.get m.regs)[0] = true)
    (_h2 : (Register.PMSCR_EL2.get m.regs)[0] = true) : ¬ NoSPEProfilingAt m := by
  rintro (h | ⟨h1', _⟩)
  · rw [hE] at h; exact Bool.noConfusion h
  · rw [h1] at h1'; exact Bool.noConfusion h1'

/-- Any machine with the three bits set to 1 (here: the registers set to `1#64`) fails the admission. -/
theorem speOn_machine_fails (m : Machine) :
    ¬ NoSPEProfilingAt (withRegs m
      (Register.PMSCR_EL2.set 1#64 (Register.PMSCR_EL1.set 1#64 (Register.PMBLIMITR_EL1.set 1#64 m.regs)))) := by
  apply not_noSPEProfilingAt_of_bits <;> simp [withRegs]

/-! ## Profile tie: FeatureImpl TME = true fails it -/

theorem not_featuresMatchProfile_of_tme (m : Machine)
    (h : ArmCert.Interface.Gen.Features.valueAt m .FEAT_TME = true) : ¬ FeaturesMatchProfile m := by
  intro hm
  have := hm .k_FEAT_TME false rfl
  rw [show toModel .k_FEAT_TME = .FEAT_TME from rfl, h] at this
  exact Bool.noConfusion this

theorem not_matchesGB10_of_tme (m : Machine)
    (h : ArmCert.Interface.Gen.Features.valueAt m .FEAT_TME = true) : ¬ matchesGB10 m :=
  fun hm => not_featuresMatchProfile_of_tme m h hm.2

/-! ## Satisfiability at the FeatureImpl level -/

/-- The decided value of each model feature (undecided rows: `false`, an arbitrary choice). -/
def gb10FeatureWitness (f : Feature) : Bool := (gb10DecidedFeature (fromModel f)).getD false

theorem feature_index_lt (f : Feature) : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
  cases f <;> decide

theorem feature_roundtrip (f : Feature) : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by
  cases f <;> rfl

/-- The FeatureImpl vector (`Vector Bool 259`, the array `valueAt` reads) holding the decided values. -/
def gb10FeatureImplWitness : Vector Bool 259 := Vector.ofFn fun i => gb10FeatureWitness (Feature_of_num i.val)

theorem valueAt_of_impl (m : Machine) (h : m.regs.FeatureImpl = gb10FeatureImplWitness) (f : Feature) :
    ArmCert.Interface.Gen.Features.valueAt m f = gb10FeatureWitness f := by
  unfold ArmCert.Interface.Gen.Features.valueAt
  rw [h, getElem!_pos gb10FeatureImplWitness _ (feature_index_lt f)]
  simp only [gb10FeatureImplWitness, Vector.getElem_ofFn]
  exact congrArg gb10FeatureWitness (feature_roundtrip f)

/-- Any machine whose FeatureImpl is the witness vector satisfies the profile tie. -/
theorem featuresMatchProfile_of_impl (m : Machine) (h : m.regs.FeatureImpl = gb10FeatureImplWitness) :
    FeaturesMatchProfile m := by
  intro k b hk
  rw [valueAt_of_impl m h, gb10FeatureWitness, from_to, hk]
  rfl

/-- SATISFIABILITY: every machine, with its FeatureImpl replaced by the witness vector, satisfies the tie. -/
theorem featuresMatchProfile_witness (m : Machine) :
    FeaturesMatchProfile (withRegs m (Register.FeatureImpl.set gb10FeatureImplWitness m.regs)) :=
  featuresMatchProfile_of_impl _ rfl

/-- The same machine with ONLY the TME slot flipped to true fails it (a concrete negative). -/
theorem tmeOn_machine_fails (m : Machine) :
    ¬ FeaturesMatchProfile (withRegs m (Register.FeatureImpl.set
      (gb10FeatureImplWitness.set (Sail.Int.toNatChecked (num_of_Feature .FEAT_TME)) true (feature_index_lt _)) m.regs)) := by
  apply not_featuresMatchProfile_of_tme
  show (gb10FeatureImplWitness.set (Sail.Int.toNatChecked (num_of_Feature .FEAT_TME)) true (feature_index_lt _))[
    Sail.Int.toNatChecked (num_of_Feature .FEAT_TME)]! = true
  rw [getElem!_pos (gb10FeatureImplWitness.set _ true (feature_index_lt .FEAT_TME)) _ (feature_index_lt _)]
  exact Vector.getElem_set_self _

/-! ## Real GB10 values on the named rows (RAW-IDREGS.json 58b7d820) -/

open ArmCertV1.Deployment.GB10Linux (rawIdRegsTypeA rawIdRegsTypeB gb10_idregs_homogeneous)

/-- Register order (generator header): dfr0, dfr1, isar0 (2), isar1, isar2, isar3, mmfr0-4, pfr0 (11), pfr1 (12), ... -/
theorem raw_named_rows_agree :
    _get_ID_AA64ISAR0_EL1_Type_TME (rawIdRegsTypeA[2]!) = 0#4 ∧ gb10FeatureWitness .FEAT_TME = false ∧
    _get_ID_AA64PFR1_EL1_Type_GCS (rawIdRegsTypeA[12]!) = 0#4 ∧ gb10FeatureWitness .FEAT_GCS = false ∧
    _get_ID_AA64PFR0_EL1_Type_SVE (rawIdRegsTypeA[11]!) = 1#4 ∧ gb10FeatureWitness .FEAT_SVE = true ∧
    _get_ID_AA64PFR1_EL1_Type_MTE (rawIdRegsTypeA[12]!) = 1#4 ∧ gb10FeatureWitness .FEAT_MTE = true := by
  refine ⟨by decide, by rfl, by decide, by rfl, by decide, by rfl, by decide, by rfl⟩

/-! ## The admission list, including noSPEProfiling -/

/-- The plain launch's admissions, r4f: the v3h passage admissions plus `noForeignWriter` (BNamedGB10Peer's N1 list)
AND the r4f window admission `noSPEProfiling` (BNamedGB10Peer's local `GB10WindowAdmissions`). -/
theorem gb10_r4f_admissions_discharged :
    (ArmCertV1.Deployment.GB10LinuxPeer.gb10PeerAdmissions.toAdmissions.noSignalDelivery ∧
      ArmCertV1.Deployment.GB10LinuxPeer.gb10PeerAdmissions.toAdmissions.noRseqAbort ∧
      ArmCertV1.Deployment.GB10LinuxPeer.gb10PeerAdmissions.toAdmissions.rseqRegistration ∧
      ArmCertV1.Deployment.GB10LinuxPeer.gb10PeerAdmissions.toAdmissions.noTracer ∧
      ArmCertV1.Deployment.GB10LinuxPeer.GB10NoForeignWriter) ∧
    GB10NoSPEProfiling :=
  ⟨gb10Peer_n1_admissions_discharged, gb10_declares_noSPEProfiling⟩

end ArmCertV1.Family.V16.R4fAdmissionChecks

#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.not_noSPEProfilingAt_of_bits
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.speOn_machine_fails
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.not_featuresMatchProfile_of_tme
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.not_matchesGB10_of_tme
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.featuresMatchProfile_witness
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.tmeOn_machine_fails
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.raw_named_rows_agree
#print axioms ArmCertV1.Family.V16.R4fAdmissionChecks.gb10_r4f_admissions_discharged
