/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6StructureDestinations
public import IsaWitness.Release.Export.L6SimdStructL5AP4
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Cycle.Proof.L6.L5B (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts


open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.ModelIface.Step.Cycle.Internal.L6Observed
open IsaWitness.Forms.Impl.Forms

def singleLoad (w : BitVec 32) : Prop :=
  w &&& 0xbf400000#32 = 0x0d400000#32

theorem singleLoad_table :
    allForms.all (fun f =>
      ((f.mask &&& 0x0d400000#32) != (f.value &&& 0xbf400000#32)) ||
      decide (f ∈ formsStructureLoads)) = true := by
  decide +kernel

omit [SailReal.Laws real] in
theorem singleLoad_form (form : ExecForm real inv w x r d cs) (word : singleLoad w) :
    d.form ∈ formsStructureLoads := by
  have hm : matchesForm d.form w = true := by
    rcases form.2.2 with ⟨hd,_⟩ | ⟨_,_,_,_,_,_,_,_,hd,_⟩
    · have cl := classify_form hd
      unfold classifyForm at cl
      have yes := List.find?_some cl
      exact yes
    · have cl := classifyAbove_form hd
      unfold classifyFormAbove at cl
      have hm := List.find?_some cl
      simp only [Bool.and_eq_true] at hm
      exact hm.2
  have hv : w &&& d.form.mask = d.form.value :=
    by
      simp only [matchesForm, Bool.and_eq_true, beq_iff_eq] at hm
      exact hm.1
  have chk := List.all_eq_true.mp singleLoad_table d.form
    (IsaWitness.Cycle.Proof.AllForms.allForms_mem _)
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at chk
  rcases chk with bad | ok
  · apply False.elim
    apply bad
    unfold singleLoad at word
    rw [← word, ← hv, ← BitVec.and_assoc, BitVec.and_comm d.form.mask]
  · exact ok

theorem singleLoad_of_mask {f : Form} (enc : w &&& f.mask = f.value)
    (m : f.mask &&& 0xbf400000#32 = 0xbf400000#32)
    (v : f.value &&& 0xbf400000#32 = 0x0d400000#32) : singleLoad w := by
  rw [← enc, BitVec.and_assoc, m] at v
  exact v

end IsaWitness.Release.L6.L5A
