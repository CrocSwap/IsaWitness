/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.GprIndexOutcome
import all IsaWitness.Chip.GB10.GprIndexOutcome
public import IsaWitness.Chip.GB10.GprMemoryOutcome
import all IsaWitness.Chip.GB10.GprMemoryOutcome
public import IsaWitness.Chip.GB10.GprPairOutcome
import all IsaWitness.Chip.GB10.GprPairOutcome
public import IsaWitness.Chip.GB10.GprRegisterOutcome
import all IsaWitness.Chip.GB10.GprRegisterOutcome
public import IsaWitness.Chip.GB10.ScalarOffsetOutcome
import all IsaWitness.Chip.GB10.ScalarOffsetOutcome

public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Regime IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception

open Forms.LoadStore.LdrImmPost in
private noncomputable def ldrPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrImmPre in
private noncomputable def ldrPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrbImmPost in
private noncomputable def ldrbPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrbPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrbImmPre in
private noncomputable def ldrbPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrbPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrhImmPost in
private noncomputable def ldrhPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrhPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrhImmPre in
private noncomputable def ldrhPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrhPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrsbImmPost in
private noncomputable def ldrsbPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrsbPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrsbImmPre in
private noncomputable def ldrsbPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrsbPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrshImmPost in
private noncomputable def ldrshPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrshPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrswImmPost in
private noncomputable def ldrswPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrswPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrswImmPre in
private noncomputable def ldrswPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrswPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrImmPost in
private noncomputable def strPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before;
        GprStoreReleaseScope atWrite va (dbytes (dsz x)) (storeAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrImmPre in
private noncomputable def strPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before;
        GprStoreReleaseScope atWrite (va + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrbImmPost in
private noncomputable def strbPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before;
        GprStoreReleaseScope atWrite va (dbytes (dsz x)) (storeAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strbPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrbImmPre in
private noncomputable def strbPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before;
        GprStoreReleaseScope atWrite (va + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strbPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrhImmPost in
private noncomputable def strhPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before;
        GprStoreReleaseScope atWrite va (dbytes (dsz x)) (storeAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strhPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrhImmPre in
private noncomputable def strhPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before;
        GprStoreReleaseScope atWrite (va + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 true cut)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strhPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.MemStep
open IsaWitness.Chip

open Forms.LoadStore.LdrImmU in
private noncomputable def ldrImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4471, 4472, 4473] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrhImmU in
private noncomputable def ldrhImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4489, 4490, 4491] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrhImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrImmU in
private noncomputable def strImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4525, 4526, 4527] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Ldur in
private noncomputable def ldurRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4616, 4617, 4618] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldur_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Stur in
private noncomputable def sturRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4637, 4638, 4639] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stur_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Chip

open Forms.LoadStore.LdpPost in
private noncomputable def ldpPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before va (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldpPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdpPre in
private noncomputable def ldpPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before (va + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldpPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdpOffset in
private noncomputable def ldpOffsetRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := ldpEntryState x s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before (va + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldpOffset_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdpswOffset in
private noncomputable def ldpswOffsetRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := ldpswEntryState x s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      SignedPairReleaseBacking (va + offset x) (pairLoadAccess (tc x) cut) before) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldpswOffset_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StpPost in
private noncomputable def stpPostRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtU : Bool, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU before));
      GprPairStoreReleaseScope atWrite va (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stpPost_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StpPre in
private noncomputable def stpPreRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (∀ rtU : Bool, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU before));
      GprPairStoreReleaseScope atWrite (va + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stpPre_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StpOffset in
private noncomputable def stpOffsetRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 false before));
      GprPairStoreReleaseScope atWrite (va + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) ∧
      (∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stpOffset_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubExtend (kind extendSites)

open Forms.LoadStore.LdrReg in
private noncomputable def ldrRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrbReg in
private noncomputable def ldrbRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrbReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrhReg in
private noncomputable def ldrhRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrhReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrsbReg in
private noncomputable def ldrsbRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrsbReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrshReg in
private noncomputable def ldrshRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrshReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrswReg in
private noncomputable def ldrswRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrswReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrReg in
private noncomputable def strRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprStoreReleaseScope before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrbReg in
private noncomputable def strbRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprStoreReleaseScope before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strbReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrhReg in
private noncomputable def strhRegRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s;
      let decoded := regOffsetState cut;
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprStoreReleaseScope before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) ∧
      (∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s;
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strhReg_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.MemStep
open IsaWitness.Chip

open Forms.LoadStore.LdrbImmU in
private noncomputable def ldrbImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4480, 4481, 4482] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrbImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrsbImmU in
private noncomputable def ldrsbImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4498, 4499, 4500] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrsbImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrshImmU in
private noncomputable def ldrshImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4507, 4508, 4509] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrshImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.LdrswImmU in
private noncomputable def ldrswImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4516, 4517, 4518] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldrswImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrbImmU in
private noncomputable def strbImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4534, 4535, 4536] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strbImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.StrhImmU in
private noncomputable def strhImmURow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4543, 4544, 4545] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_strhImmU_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Ldurb in
private noncomputable def ldurbRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4619, 4620, 4621] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldurb_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Ldurh in
private noncomputable def ldurhRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4622, 4623, 4624] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldurh_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Ldursh in
private noncomputable def ldurshRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4628, 4629, 4630] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldursh_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Ldursw in
private noncomputable def ldurswRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4631, 4632, 4633] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldursw_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Sturb in
private noncomputable def sturbRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4640, 4641, 4642] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_sturb_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


open Forms.LoadStore.Sturh in
private noncomputable def sturhRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState form [4643, 4644, 4645] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_sturh_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

noncomputable def releaseGprMemoryRows : List ReleaseOutcomeForm := [
  ldrPostRow, ldrPreRow, ldrbPostRow, ldrbPreRow, ldrhPostRow, ldrhPreRow, ldrsbPostRow, ldrsbPreRow, ldrshPostRow, ldrswPostRow, ldrswPreRow, strPostRow, strPreRow, strbPostRow, strbPreRow, strhPostRow, strhPreRow, ldrImmURow, ldrhImmURow, strImmURow, ldurRow, sturRow, ldpPostRow, ldpPreRow, ldpOffsetRow, ldpswOffsetRow, stpPostRow, stpPreRow, stpOffsetRow, ldrRegRow, ldrbRegRow, ldrhRegRow, ldrsbRegRow, ldrshRegRow, ldrswRegRow, strRegRow, strbRegRow, strhRegRow, ldrbImmURow, ldrsbImmURow, ldrshImmURow, ldrswImmURow, strbImmURow, strhImmURow, ldurbRow, ldurhRow, ldurshRow, ldurswRow, sturbRow, sturhRow
]

end IsaWitness.Chip.GB10
end
