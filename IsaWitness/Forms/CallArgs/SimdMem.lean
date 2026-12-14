module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.SimdFpLiteral.Table0
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for `SimdFp*` and `SimdStructure` (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Kit.CallArgs.Rules IsaWitness.Forms.Kit.CallArgs.Walk
open IsaWitness.Forms.Kit.CallArgs.Mem
public section

theorem LdstKit.structureLane_bytesOK (l : LdstKit.StructureLaneSize) : BytesOK l.bytes := by
  cases l <;> simp [BytesOK, LdstKit.StructureLaneSize.bytes]

theorem LdstKit.ca_readVectorPair [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (size : LdstKit.VectorTransferSize) (addr : BitVec 64) (acc : Model.AccessDescriptor)
    (k : BitVec size.bits → BitVec size.bits → Prog)
    (hacc : ∀ r, G r → ReadAccOK r acc)
    (hk : ∀ a b, CA (fun r => ReadAccOK r acc) (k a b)) :
    CA G (LdstKit.readVectorPair size addr acc k) :=
  ca_mono hacc (by
    unfold LdstKit.readVectorPair
    exact ca_memRead (vectorTransferSize_bytesOK size) fun a =>
      ca_memRead (vectorTransferSize_bytesOK size) fun b => hk a b)

theorem LdstKit.ca_storeVectorPair [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (size : LdstKit.VectorTransferSize) (rt rt2 : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → WriteAccOK r acc) (hk : CA0 k) :
    CA G (LdstKit.storeVectorPair size rt rt2 addr acc k) :=
  ca_mono hacc (by
    unfold LdstKit.storeVectorPair
    exact ca_peek fun _ => ca_peek fun _ =>
      ca_memWrite (vectorTransferSize_bytesOK size) fun _ =>
        ca_memWrite (vectorTransferSize_bytesOK size) fun _ => ca_of_ca0 hk)

theorem LdstKit.ca_storeStructureLane [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (sz : LdstKit.StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → WriteAccOK r acc) (hk : CA (fun r => WriteAccOK r acc) k) :
    CA G (LdstKit.storeStructureLane sz e rt addr acc k) :=
  ca_mono hacc (by
    unfold LdstKit.storeStructureLane
    exact ca_peek fun _ =>
      ca_memWrite (LdstKit.structureLane_bytesOK sz.lane) fun _ => hk)

theorem LdstKit.ca_loadStructureLane [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (sz : LdstKit.StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : CA (fun r => ReadAccOK r acc) k) :
    CA G (LdstKit.loadStructureLane sz e rt addr acc k) :=
  ca_mono hacc (by
    unfold LdstKit.loadStructureLane
    exact ca_peek fun cur =>
      ca_memRead (LdstKit.structureLane_bytesOK sz.lane) fun lane =>
        ca_thenWriteV_read rt _ hk)

theorem LdstKit.ca_replicateProg [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (sz : LdstKit.StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : CA (fun r => ReadAccOK r acc) k) :
    CA G (LdstKit.replicateProg sz rt addr acc k) :=
  ca_mono hacc (by
    unfold LdstKit.replicateProg
    exact ca_memRead (LdstKit.structureLane_bytesOK sz.lane) fun _ => ca_thenWriteV_read rt _ hk)

theorem LdstKit.ca_replicateProgN [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (sz : LdstKit.StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : CA (fun r => ReadAccOK r acc) k) :
    CA G (LdstKit.replicateProgN sz rt addr acc k) :=
  ca_mono hacc (by
    unfold LdstKit.replicateProgN
    exact ca_memRead (LdstKit.structureLane_bytesOK sz.lane) fun _ => ca_thenWriteV_read rt _ hk)

ca_rule LdstKit.readVectorPair LdstKit.ca_readVectorPair
ca_rule LdstKit.storeVectorPair LdstKit.ca_storeVectorPair
ca_rule LdstKit.storeStructureLane LdstKit.ca_storeStructureLane
ca_rule LdstKit.loadStructureLane LdstKit.ca_loadStructureLane
ca_rule LdstKit.replicateProg LdstKit.ca_replicateProg
ca_rule LdstKit.replicateProgN LdstKit.ca_replicateProgN

private theorem markASIMDAcqRel_read (r : Model.Regs) (acc : Model.AccessDescriptor)
    (h : ReadAccOK r acc) : ReadAccOK r (Mem.markASIMDAcqRel .MemOp_LOAD acc) := by
  rcases h with ⟨a, b, c, d, e, f, g, h_, i, j, k, l, m, n⟩
  exact ⟨a, b, c, d, e, f, g, h_, i, j, k, l, m, n⟩

private theorem markASIMDAcqRel_write (tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WriteAccOK r
      (Mem.markASIMDAcqRel .MemOp_STORE (Std.Mem.accASIMD0 .MemOp_STORE false tc D r)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun h => False.elim (Bool.false_ne_true h),
      fun _ => Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem LdstKit.ca_orderedVectorProg [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    (size : LdstKit.VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) :
    CA0 (LdstKit.orderedVectorProg size load rn rt offset) := by
  unfold LdstKit.orderedVectorProg LdstKit.vectorMemoryBaseProg
  refine checkAdvSimd (bump (bump (choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc => ?_)))))
  refine ca_baseProg rn _ fun base => ?_
  cases load
  · exact ca_storeVectorThen size rt (base + offset) _ _
      (fun r ⟨_, heq⟩ => by rw [← heq]; exact markASIMDAcqRel_write _ D r)
      (by ca_walk)
  · exact ca_loadVectorThen size rt (base + offset) _ _
      (fun r ⟨_, heq⟩ => by rw [← heq]; exact markASIMDAcqRel_read r _ (accASIMD0_read false _ D r))
      (by ca_walk)

ca_rule LdstKit.orderedVectorProg LdstKit.ca_orderedVectorProg

theorem LdstKit.ca_transferLoopProg [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} (selem : Nat) (load : Bool)
    (format : LdstKit.SingleStructureFormat load) (rt : Fin 32)
    (base : BitVec 64) (acc : Model.AccessDescriptor) (finish : BitVec 64 → Prog)
    (hacc : ∀ r, G r → AccOK (LdstKit.structureOp load) r acc)
    (hfin : ∀ a, CA0 (finish a)) :
    CA G (LdstKit.transferLoopProg selem load format rt base acc finish) := by
  refine ca_mono hacc ?_
  cases format with
  | lane width index =>
    unfold LdstKit.transferLoopProg
    cases load
    · exact ca_rangeTransfer selem _ _ _ (fun _ a k hk => by
        unfold LdstKit.laneStepProg
        exact LdstKit.ca_storeStructureLane _ _ _ _ _ _ (fun _ h => h) (hk _))
        (fun st => ca_of_ca0 (hfin st.1))
    · exact ca_rangeTransfer selem _ _ _ (fun _ a k hk => by
        unfold LdstKit.laneStepProg
        exact LdstKit.ca_loadStructureLane _ _ _ _ _ _ (fun _ h => h) (hk _))
        (fun st => ca_of_ca0 (hfin st.1))
  | replicate sz =>
    unfold LdstKit.transferLoopProg
    exact ca_rangeTransfer selem _ _ _ (fun _ a k hk => by
      unfold LdstKit.replicateStepProg
      exact LdstKit.ca_replicateProgN _ _ _ _ _ (fun _ h => h) (hk _))
      (fun st => ca_of_ca0 (hfin st.1))

theorem LdstKit.ca_structureElements [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} (sz : LdstKit.StructureSize) (load : Bool)
    (base : BitVec 64) (acc : Model.AccessDescriptor) (regs : Nat) (rt : Fin 32)
    (offset : BitVec 64) (k : BitVec 64 → Prog)
    (hacc : ∀ r, G r → AccOK (LdstKit.structureOp load) r acc)
    (hk : ∀ a, CA (fun r => AccOK (LdstKit.structureOp load) r acc) (k a)) :
    CA G (LdstKit.structureElements sz load base acc regs rt offset k) := by
  refine ca_mono hacc ?_
  unfold LdstKit.structureElements
  cases load
  · exact ca_rangeTransfer sz.elements _ _ _ (fun e a rest hrest => by
      unfold LdstKit.structureRegisters
      exact ca_rangeTransfer regs _ _ _ (fun _ c k' hk' => by
        unfold LdstKit.elementProg
        exact LdstKit.ca_storeStructureLane _ _ _ _ _ _ (fun _ h => h) (hk' _))
        (fun c => hrest c.1)) hk
  · exact ca_rangeTransfer sz.elements _ _ _ (fun e a rest hrest => by
      unfold LdstKit.structureRegisters
      exact ca_rangeTransfer regs _ _ _ (fun _ c k' hk' => by
        unfold LdstKit.elementProg
        exact LdstKit.ca_loadStructureLane _ _ _ _ _ _ (fun _ h => h) (hk' _))
        (fun c => hrest c.1)) hk

theorem LdstKit.ca_structureTransfers [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} (sz : LdstKit.StructureSize) (shape : LdstKit.StructureShape)
    (load : Bool) (base : BitVec 64) (acc : Model.AccessDescriptor) (rt : Fin 32)
    (offset : BitVec 64) (k : BitVec 64 → Prog)
    (hacc : ∀ r, G r → AccOK (LdstKit.structureOp load) r acc)
    (hk : ∀ a, CA0 (k a)) :
    CA G (LdstKit.structureTransfers sz shape load base acc rt offset k) := by
  refine ca_mono hacc ?_
  unfold LdstKit.structureTransfers
  exact ca_rangeTransfer shape.repeats _ _ _ (fun r a rest hrest =>
    LdstKit.ca_structureElements sz load base acc shape.registers _ a rest (fun _ h => h) hrest)
    (fun a => ca_of_ca0 (hk a))

theorem LdstKit.ca_structureRegisters [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} (sz : LdstKit.StructureSize) (load : Bool)
    (base : BitVec 64) (acc : Model.AccessDescriptor) (count e : Nat)
    (a : LdstKit.StructureCursor) (k : LdstKit.StructureCursor → Prog)
    (hacc : ∀ r, G r → AccOK (LdstKit.structureOp load) r acc)
    (hk : ∀ c, CA (fun r => AccOK (LdstKit.structureOp load) r acc) (k c)) :
    CA G (LdstKit.structureRegisters sz load base acc count e a k) := by
  refine ca_mono hacc ?_
  unfold LdstKit.structureRegisters
  cases load
  · exact ca_rangeTransfer count _ _ _ (fun _ c k' hk' => by
      unfold LdstKit.elementProg
      exact LdstKit.ca_storeStructureLane _ _ _ _ _ _ (fun _ h => h) (hk' _)) hk
  · exact ca_rangeTransfer count _ _ _ (fun _ c k' hk' => by
      unfold LdstKit.elementProg
      exact LdstKit.ca_loadStructureLane _ _ _ _ _ _ (fun _ h => h) (hk' _)) hk

ca_rule LdstKit.transferLoopProg LdstKit.ca_transferLoopProg
ca_rule LdstKit.structureElements LdstKit.ca_structureElements
ca_rule LdstKit.structureRegisters LdstKit.ca_structureRegisters
ca_rule LdstKit.structureTransfers LdstKit.ca_structureTransfers

theorem Forms.SimdFpImmediate.Ldur.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpImmediate.Ldur.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpImmediate.StrPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpImmediate.LdrPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpImmediate.LdrPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpImmediate.StrPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpImmediate.Stur.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpImmediate.Stur.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpLiteral.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpLiteral.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpOrdered.Stlur.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpOrdered.Stlur.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpOrdered.Ldapur.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.StpPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.StpPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.LdpPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.LdpPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.LdpOffset.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.LdpOffset.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.StpPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.StpPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.LdpPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.LdpPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.Stnp.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.Stnp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.StpOffset.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.StpOffset.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpPair.Ldnp.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpPair.Ldnp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpRegister.Ldr.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpRegister.Ldr.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpRegister.Str.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpRegister.Str.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpUnsigned.Ldr.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdFpUnsigned.Str.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdFpUnsigned.Str.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St4LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St1Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St2MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St1MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St3.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St3.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld2LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld3Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld3MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld2.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St3Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St2LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld1Replicate.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld1Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld2Replicate.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld4LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld4Replicate.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St4Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St3MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St1LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St4MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld2Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld4.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld4.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St1.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld4Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St2.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St2Lane.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St3LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.St4.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.St4.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld1.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld2MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld4MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld3Replicate.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld1LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld3.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld3.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld1MultiplePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.SimdStructure.Ld3LanePost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts] :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
