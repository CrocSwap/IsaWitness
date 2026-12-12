/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.RegOffset.Defs
import all IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Kit.LoadStore.WbDecode.Defs
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.LoadStore
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem singleLoad (l1 l2 sz reg : Nat) (sg : Bool) (rn rt : BitVec 5)
    (off : BitVec 64) (post wb unk tc : Bool) :
    FaultOrder (loadProg l1 l2 sz reg sg rn rt off post wb unk tc) := by
  unfold loadProg
  exact closed.bump (closed.bump (accGpr _ _ _ _ fun _ => base rn fun addr =>
    call (fun _ h => h) (fun _ => trivial) fun _ => afterWrite (wbQuiet rn wb unk (addr + off))))

theorem singleStore (l1 l2 sz : Nat) (rn rt : BitVec 5)
    (off : BitVec 64) (post wb unk data tc : Bool) :
    FaultOrder (storeProg l1 l2 sz rn rt off post wb unk data tc) := by
  unfold storeProg
  exact closed.bump (closed.bump (accGpr _ _ _ _ fun _ => base rn fun addr =>
    storeData sz rt data fun _ =>
    call (fun _ h => h) (fun _ => trivial) fun _ => wbEnd rn wb unk (addr + off)))

theorem unsignedLoad (sz reg : Nat) (sg : Bool) (rn rt : BitVec 5) (off : BitVec 64) :
    FaultOrder (loadUProg sz reg sg rn rt off) :=
  singleLoad 4463 4464 sz reg sg rn rt off false false false (rn.toNat != 31)

theorem unsignedStore (sz : Nat) (rn rt : BitVec 5) (off : BitVec 64) :
    FaultOrder (storeUProg sz rn rt off) :=
  singleStore 4463 4464 sz rn rt off false false false false (rn.toNat != 31)

theorem regLoad (sz reg : Nat) (sg : Bool) (rn rt rm : BitVec 5) (ext : ExtendType) (sh : Nat) :
    FaultOrder (regLoadProg sz reg sg rn rt rm ext sh) := by
  unfold regLoadProg
  exact peek fun _ => closed.bumps _ (singleLoad _ _ _ _ _ _ _ _ _ _ _ _)

theorem regStore (sz : Nat) (rn rt rm : BitVec 5) (ext : ExtendType) (sh : Nat) :
    FaultOrder (regStoreProg sz rn rt rm ext sh) := by
  unfold regStoreProg
  exact peek fun _ => closed.bumps _ (singleStore _ _ _ _ _ _ _ _ _ _ _)

theorem regOffset (ok b : Bool) (ks : List Nat) {k : Prog} (hk : FaultOrder k) :
    FaultOrder (regDecode ok b ks k) := by
  cases ok
  · exact eod b fail
  · exact closed.bumps ks (eod b hk)

theorem singleOverlap (b ov : Bool) {k : Bool → Bool → Prog} (h : ∀ w u, FaultOrder (k w u)) :
    FaultOrder (wbOverlapLD b ov k) := by
  unfold wbOverlapLD
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h true true)
    · exact eod b (h false false)
  · exact eod b (h true false)

end FaultOrder

private theorem censusLdrReg : CensusFaultForm LdrReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrReg.D LdrReg.form.seeIndex [] ?_⟩
  intro b v
  unfold LdrReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regLoad

private theorem censusLdrbReg : CensusFaultForm LdrbReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrbReg.D LdrbReg.form.seeIndex [] ?_⟩
  intro b v
  unfold LdrbReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regLoad

private theorem censusLdrhReg : CensusFaultForm LdrhReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrhReg.D LdrhReg.form.seeIndex [] ?_⟩
  intro b v
  unfold LdrhReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regLoad

private theorem censusLdrsbReg : CensusFaultForm LdrsbReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrsbReg.D LdrsbReg.form.seeIndex [] ?_⟩
  intro b v
  unfold LdrsbReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regLoad

private theorem censusLdrshReg : CensusFaultForm LdrshReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrshReg.D LdrshReg.form.seeIndex [] ?_⟩
  intro b v
  unfold LdrshReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regLoad

private theorem censusLdrswReg : CensusFaultForm LdrswReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrswReg.D LdrswReg.form.seeIndex [] ?_⟩
  intro b v
  unfold LdrswReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regLoad

private theorem censusStrReg : CensusFaultForm StrReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrReg.D StrReg.form.seeIndex [] ?_⟩
  intro b v
  unfold StrReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regStore

private theorem censusStrbReg : CensusFaultForm StrbReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrbReg.D StrbReg.form.seeIndex [] ?_⟩
  intro b v
  unfold StrbReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regStore

private theorem censusStrhReg : CensusFaultForm StrhReg.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrhReg.D StrhReg.form.seeIndex [] ?_⟩
  intro b v
  unfold StrhReg.D
  apply FaultOrder.regOffset
  apply FaultOrder.regStore

private theorem censusLdrImmPost : CensusFaultForm LdrImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrImmPost.D LdrImmPost.form.seeIndex [4465, 4466, 4467] ?_⟩
  intro b v
  unfold LdrImmPost.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrImmPre : CensusFaultForm LdrImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrImmPre.D LdrImmPre.form.seeIndex [4468, 4469, 4470] ?_⟩
  intro b v
  unfold LdrImmPre.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrbImmPost : CensusFaultForm LdrbImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrbImmPost.D LdrbImmPost.form.seeIndex [4474, 4475, 4476] ?_⟩
  intro b v
  unfold LdrbImmPost.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrbImmPre : CensusFaultForm LdrbImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrbImmPre.D LdrbImmPre.form.seeIndex [4477, 4478, 4479] ?_⟩
  intro b v
  unfold LdrbImmPre.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrhImmPost : CensusFaultForm LdrhImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrhImmPost.D LdrhImmPost.form.seeIndex [4483, 4484, 4485] ?_⟩
  intro b v
  unfold LdrhImmPost.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrhImmPre : CensusFaultForm LdrhImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrhImmPre.D LdrhImmPre.form.seeIndex [4486, 4487, 4488] ?_⟩
  intro b v
  unfold LdrhImmPre.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrsbImmPost : CensusFaultForm LdrsbImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrsbImmPost.D LdrsbImmPost.form.seeIndex [4492, 4493, 4494] ?_⟩
  intro b v
  unfold LdrsbImmPost.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrsbImmPre : CensusFaultForm LdrsbImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrsbImmPre.D LdrsbImmPre.form.seeIndex [4495, 4496, 4497] ?_⟩
  intro b v
  unfold LdrsbImmPre.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrshImmPost : CensusFaultForm LdrshImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrshImmPost.D LdrshImmPost.form.seeIndex [4501, 4502, 4503] ?_⟩
  intro b v
  unfold LdrshImmPost.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrshImmPre : CensusFaultForm LdrshImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrshImmPre.D LdrshImmPre.form.seeIndex [4504, 4505, 4506] ?_⟩
  intro b v
  unfold LdrshImmPre.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrswImmPost : CensusFaultForm LdrswImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrswImmPost.D LdrswImmPost.form.seeIndex [4510, 4511, 4512] ?_⟩
  intro b v
  unfold LdrswImmPost.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdrswImmPre : CensusFaultForm LdrswImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases LdrswImmPre.D LdrswImmPre.form.seeIndex [4513, 4514, 4515] ?_⟩
  intro b v
  unfold LdrswImmPre.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusStrImmPost : CensusFaultForm StrImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrImmPost.D StrImmPost.form.seeIndex [4519, 4520, 4521] ?_⟩
  intro b v
  unfold StrImmPost.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusStrImmPre : CensusFaultForm StrImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrImmPre.D StrImmPre.form.seeIndex [4522, 4523, 4524] ?_⟩
  intro b v
  unfold StrImmPre.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusStrbImmPost : CensusFaultForm StrbImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrbImmPost.D StrbImmPost.form.seeIndex [4528, 4529, 4530] ?_⟩
  intro b v
  unfold StrbImmPost.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusStrbImmPre : CensusFaultForm StrbImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrbImmPre.D StrbImmPre.form.seeIndex [4531, 4532, 4533] ?_⟩
  intro b v
  unfold StrbImmPre.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusStrhImmPost : CensusFaultForm StrhImmPost.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrhImmPost.D StrhImmPost.form.seeIndex [4537, 4538, 4539] ?_⟩
  intro b v
  unfold StrhImmPost.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusStrhImmPre : CensusFaultForm StrhImmPre.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases StrhImmPre.D StrhImmPre.form.seeIndex [4540, 4541, 4542] ?_⟩
  intro b v
  unfold StrhImmPre.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusLdrImmU : CensusFaultForm LdrImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases LdrImmU.execSpec LdrImmU.form.seeIndex [4471, 4472, 4473] ?_⟩
  intro v
  exact FaultOrder.unsignedLoad _ _ _ _ _ _

private theorem censusLdrbImmU : CensusFaultForm LdrbImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases LdrbImmU.execSpec LdrbImmU.form.seeIndex [4480, 4481, 4482] ?_⟩
  intro v
  exact FaultOrder.unsignedLoad _ _ _ _ _ _

private theorem censusLdrhImmU : CensusFaultForm LdrhImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases LdrhImmU.execSpec LdrhImmU.form.seeIndex [4489, 4490, 4491] ?_⟩
  intro v
  exact FaultOrder.unsignedLoad _ _ _ _ _ _

private theorem censusLdrsbImmU : CensusFaultForm LdrsbImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases LdrsbImmU.execSpec LdrsbImmU.form.seeIndex [4498, 4499, 4500] ?_⟩
  intro v
  exact FaultOrder.unsignedLoad _ _ _ _ _ _

private theorem censusLdrshImmU : CensusFaultForm LdrshImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases LdrshImmU.execSpec LdrshImmU.form.seeIndex [4507, 4508, 4509] ?_⟩
  intro v
  exact FaultOrder.unsignedLoad _ _ _ _ _ _

private theorem censusLdrswImmU : CensusFaultForm LdrswImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases LdrswImmU.execSpec LdrswImmU.form.seeIndex [4516, 4517, 4518] ?_⟩
  intro v
  exact FaultOrder.unsignedLoad _ _ _ _ _ _

private theorem censusStrImmU : CensusFaultForm StrImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases StrImmU.execSpec StrImmU.form.seeIndex [4525, 4526, 4527] ?_⟩
  intro v
  exact FaultOrder.unsignedStore _ _ _ _

private theorem censusStrbImmU : CensusFaultForm StrbImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases StrbImmU.execSpec StrbImmU.form.seeIndex [4534, 4535, 4536] ?_⟩
  intro v
  exact FaultOrder.unsignedStore _ _ _ _

private theorem censusStrhImmU : CensusFaultForm StrhImmU.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.cases StrhImmU.execSpec StrhImmU.form.seeIndex [4543, 4544, 4545] ?_⟩
  intro v
  exact FaultOrder.unsignedStore _ _ _ _

private theorem censusLdur : CensusFaultForm Ldur.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldur.D Ldur.form.seeIndex [4616, 4617, 4618] ?_⟩
  intro b v
  unfold Ldur.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdurb : CensusFaultForm Ldurb.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldurb.D Ldurb.form.seeIndex [4619, 4620, 4621] ?_⟩
  intro b v
  unfold Ldurb.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdurh : CensusFaultForm Ldurh.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldurh.D Ldurh.form.seeIndex [4622, 4623, 4624] ?_⟩
  intro b v
  unfold Ldurh.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdursb : CensusFaultForm Ldursb.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldursb.D Ldursb.form.seeIndex [4625, 4626, 4627] ?_⟩
  intro b v
  unfold Ldursb.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdursh : CensusFaultForm Ldursh.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldursh.D Ldursh.form.seeIndex [4628, 4629, 4630] ?_⟩
  intro b v
  unfold Ldursh.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusLdursw : CensusFaultForm Ldursw.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldursw.D Ldursw.form.seeIndex [4631, 4632, 4633] ?_⟩
  intro b v
  unfold Ldursw.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.singleLoad

private theorem censusStur : CensusFaultForm Stur.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Stur.D Stur.form.seeIndex [4637, 4638, 4639] ?_⟩
  intro b v
  unfold Stur.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusSturb : CensusFaultForm Sturb.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Sturb.D Sturb.form.seeIndex [4640, 4641, 4642] ?_⟩
  intro b v
  unfold Sturb.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusSturh : CensusFaultForm Sturh.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Sturh.D Sturh.form.seeIndex [4643, 4644, 4645] ?_⟩
  intro b v
  unfold Sturh.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.singleStore

private theorem censusLdtr : CensusFaultForm Ldtr.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldtr.D Ldtr.form.seeIndex [4585, 4586, 4587] ?_⟩
  intro b v
  unfold Ldtr.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleLoad

private theorem censusLdtrb : CensusFaultForm Ldtrb.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldtrb.D Ldtrb.form.seeIndex [4588, 4589, 4590] ?_⟩
  intro b v
  unfold Ldtrb.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleLoad

private theorem censusLdtrh : CensusFaultForm Ldtrh.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldtrh.D Ldtrh.form.seeIndex [4591, 4592, 4593] ?_⟩
  intro b v
  unfold Ldtrh.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleLoad

private theorem censusLdtrsb : CensusFaultForm Ldtrsb.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldtrsb.D Ldtrsb.form.seeIndex [4594, 4595, 4596] ?_⟩
  intro b v
  unfold Ldtrsb.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleLoad

private theorem censusLdtrsh : CensusFaultForm Ldtrsh.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldtrsh.D Ldtrsh.form.seeIndex [4597, 4598, 4599] ?_⟩
  intro b v
  unfold Ldtrsh.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleLoad

private theorem censusLdtrsw : CensusFaultForm Ldtrsw.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Ldtrsw.D Ldtrsw.form.seeIndex [4600, 4601, 4602] ?_⟩
  intro b v
  unfold Ldtrsw.D
  apply FaultOrder.singleOverlap
  intro _ _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleLoad

private theorem censusSttr : CensusFaultForm Sttr.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Sttr.D Sttr.form.seeIndex [4603, 4604, 4605] ?_⟩
  intro b v
  unfold Sttr.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleStore

private theorem censusSttrb : CensusFaultForm Sttrb.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Sttrb.D Sttrb.form.seeIndex [4606, 4607, 4608] ?_⟩
  intro b v
  unfold Sttrb.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleStore

private theorem censusSttrh : CensusFaultForm Sttrh.witness := by
  refine ⟨by decide +kernel,
    FaultOrder.eodCases Sttrh.D Sttrh.form.seeIndex [4609, 4610, 4611] ?_⟩
  intro b v
  unfold Sttrh.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.closed.bump
  apply FaultOrder.singleStore

@[expose] noncomputable def formsGprSingles : List Form :=
  [LdrReg.form,
   LdrbReg.form,
   LdrhReg.form,
   LdrsbReg.form,
   LdrshReg.form,
   LdrswReg.form,
   StrReg.form,
   StrbReg.form,
   StrhReg.form,
   LdrImmPost.form,
   LdrImmPre.form,
   LdrbImmPost.form,
   LdrbImmPre.form,
   LdrhImmPost.form,
   LdrhImmPre.form,
   LdrsbImmPost.form,
   LdrsbImmPre.form,
   LdrshImmPost.form,
   LdrshImmPre.form,
   LdrswImmPost.form,
   LdrswImmPre.form,
   StrImmPost.form,
   StrImmPre.form,
   StrbImmPost.form,
   StrbImmPre.form,
   StrhImmPost.form,
   StrhImmPre.form,
   LdrImmU.form,
   LdrbImmU.form,
   LdrhImmU.form,
   LdrsbImmU.form,
   LdrshImmU.form,
   LdrswImmU.form,
   StrImmU.form,
   StrbImmU.form,
   StrhImmU.form,
   Ldur.form,
   Ldurb.form,
   Ldurh.form,
   Ldursb.form,
   Ldursh.form,
   Ldursw.form,
   Stur.form,
   Sturb.form,
   Sturh.form,
   Ldtr.form,
   Ldtrb.form,
   Ldtrh.form,
   Ldtrsb.form,
   Ldtrsh.form,
   Ldtrsw.form,
   Sttr.form,
   Sttrb.form,
   Sttrh.form]

theorem checkedGprSingles : CheckedCensus formsGprSingles := by
  refine CheckedCensus.cons LdrReg.witness rfl censusLdrReg ?_
  refine CheckedCensus.cons LdrbReg.witness rfl censusLdrbReg ?_
  refine CheckedCensus.cons LdrhReg.witness rfl censusLdrhReg ?_
  refine CheckedCensus.cons LdrsbReg.witness rfl censusLdrsbReg ?_
  refine CheckedCensus.cons LdrshReg.witness rfl censusLdrshReg ?_
  refine CheckedCensus.cons LdrswReg.witness rfl censusLdrswReg ?_
  refine CheckedCensus.cons StrReg.witness rfl censusStrReg ?_
  refine CheckedCensus.cons StrbReg.witness rfl censusStrbReg ?_
  refine CheckedCensus.cons StrhReg.witness rfl censusStrhReg ?_
  refine CheckedCensus.cons LdrImmPost.witness rfl censusLdrImmPost ?_
  refine CheckedCensus.cons LdrImmPre.witness rfl censusLdrImmPre ?_
  refine CheckedCensus.cons LdrbImmPost.witness rfl censusLdrbImmPost ?_
  refine CheckedCensus.cons LdrbImmPre.witness rfl censusLdrbImmPre ?_
  refine CheckedCensus.cons LdrhImmPost.witness rfl censusLdrhImmPost ?_
  refine CheckedCensus.cons LdrhImmPre.witness rfl censusLdrhImmPre ?_
  refine CheckedCensus.cons LdrsbImmPost.witness rfl censusLdrsbImmPost ?_
  refine CheckedCensus.cons LdrsbImmPre.witness rfl censusLdrsbImmPre ?_
  refine CheckedCensus.cons LdrshImmPost.witness rfl censusLdrshImmPost ?_
  refine CheckedCensus.cons LdrshImmPre.witness rfl censusLdrshImmPre ?_
  refine CheckedCensus.cons LdrswImmPost.witness rfl censusLdrswImmPost ?_
  refine CheckedCensus.cons LdrswImmPre.witness rfl censusLdrswImmPre ?_
  refine CheckedCensus.cons StrImmPost.witness rfl censusStrImmPost ?_
  refine CheckedCensus.cons StrImmPre.witness rfl censusStrImmPre ?_
  refine CheckedCensus.cons StrbImmPost.witness rfl censusStrbImmPost ?_
  refine CheckedCensus.cons StrbImmPre.witness rfl censusStrbImmPre ?_
  refine CheckedCensus.cons StrhImmPost.witness rfl censusStrhImmPost ?_
  refine CheckedCensus.cons StrhImmPre.witness rfl censusStrhImmPre ?_
  refine CheckedCensus.cons LdrImmU.witness rfl censusLdrImmU ?_
  refine CheckedCensus.cons LdrbImmU.witness rfl censusLdrbImmU ?_
  refine CheckedCensus.cons LdrhImmU.witness rfl censusLdrhImmU ?_
  refine CheckedCensus.cons LdrsbImmU.witness rfl censusLdrsbImmU ?_
  refine CheckedCensus.cons LdrshImmU.witness rfl censusLdrshImmU ?_
  refine CheckedCensus.cons LdrswImmU.witness rfl censusLdrswImmU ?_
  refine CheckedCensus.cons StrImmU.witness rfl censusStrImmU ?_
  refine CheckedCensus.cons StrbImmU.witness rfl censusStrbImmU ?_
  refine CheckedCensus.cons StrhImmU.witness rfl censusStrhImmU ?_
  refine CheckedCensus.cons Ldur.witness rfl censusLdur ?_
  refine CheckedCensus.cons Ldurb.witness rfl censusLdurb ?_
  refine CheckedCensus.cons Ldurh.witness rfl censusLdurh ?_
  refine CheckedCensus.cons Ldursb.witness rfl censusLdursb ?_
  refine CheckedCensus.cons Ldursh.witness rfl censusLdursh ?_
  refine CheckedCensus.cons Ldursw.witness rfl censusLdursw ?_
  refine CheckedCensus.cons Stur.witness rfl censusStur ?_
  refine CheckedCensus.cons Sturb.witness rfl censusSturb ?_
  refine CheckedCensus.cons Sturh.witness rfl censusSturh ?_
  refine CheckedCensus.cons Ldtr.witness rfl censusLdtr ?_
  refine CheckedCensus.cons Ldtrb.witness rfl censusLdtrb ?_
  refine CheckedCensus.cons Ldtrh.witness rfl censusLdtrh ?_
  refine CheckedCensus.cons Ldtrsb.witness rfl censusLdtrsb ?_
  refine CheckedCensus.cons Ldtrsh.witness rfl censusLdtrsh ?_
  refine CheckedCensus.cons Ldtrsw.witness rfl censusLdtrsw ?_
  refine CheckedCensus.cons Sttr.witness rfl censusSttr ?_
  refine CheckedCensus.cons Sttrb.witness rfl censusSttrb ?_
  refine CheckedCensus.cons Sttrh.witness rfl censusSttrh ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
