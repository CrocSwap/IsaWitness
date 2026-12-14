/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads

/-! # `FormsStep` SIMD single-structure kit (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleKit

variable
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]

def nextVectorReg (rt : Fin 32) : Fin 32 :=
  ⟨(rt.val + 1) % 32, Nat.mod_lt _ (by decide)⟩

def repeatedLaneN (sz : StructureSize) (v : BitVec sz.lane.bits) : BitVec sz.bits :=
  Sail.BitVec.castWidth (BitVec.replicateBits v sz.elements)

def replicateProgN (sz : StructureSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .call (fun _ => .mem (.read addr sz.lane.bytes acc)) fun lane =>
    (SimdReg.writeV rt (fun _ => repeatedLaneN sz lane)).thenProg next

noncomputable def replicateStepModel (sz : StructureSize) (base : BitVec 64)
    (acc : AccessDescriptor) (_ : Int) (st : BitVec sz.lane.bits × BitVec 64 × Int) :
    SailM (BitVec sz.lane.bits × BitVec 64 × Int) := do
  let (_, offs, t) := st
  let w__2 ← (Sail.BitVec.castWidth <$>
    Mem_read (base + offs) (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8)) acc :
    SailM (BitVec (sz.lane.bits / 8 * 8)))
  let element : BitVec sz.lane.bits := Sail.BitVec.castWidth w__2
  V_set t sz.bits
    (Sail.BitVec.castWidth (BitVec.replicateBits element
      (Sail.Int.toNatChecked (Int.ediv sz.bits sz.lane.bits))))
  let offs : BitVec 64 := BitVec.addInt offs (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8))
  let t : Int := fmod_int (t + 1) 32
  pure (element, offs, t)

noncomputable def laneStepModel (width : StructureLaneSize) (load : Bool) (index : Int)
    (base : BitVec 64) (acc : AccessDescriptor) (_ : Int)
    (st : BitVec 64 × BitVec 128 × Int) : SailM (BitVec 64 × BitVec 128 × Int) := do
  let (offs, rval, t) := st
  let w__3 ← V_read t 128
  let rval : BitVec 128 := w__3
  let rval ←
    if BEq.beq (structureOp load) MemOp.MemOp_LOAD then do
      let w__4 ← (Sail.BitVec.castWidth <$>
        Mem_read (base + offs) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc :
        SailM (BitVec (width.bits / 8 * 8)))
      let w__5 ← (Sail.BitVec.castWidth <$>
        Elem_set rval index width.bits (Sail.BitVec.castWidth w__4) : SailM (BitVec 128))
      let rval : BitVec 128 := w__5
      V_set t 128 rval
      pure rval
    else do
      let w__6 ← (Sail.BitVec.castWidth <$> Elem_read rval index width.bits :
        SailM (BitVec (Sail.Int.toNatChecked (Sail.Int.toNatChecked (Int.ediv width.bits 8)) * 8)))
      Mem_set (base + offs) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc
        (Sail.BitVec.castWidth w__6)
      pure rval
  let offs : BitVec 64 := BitVec.addInt offs (Sail.Int.toNatChecked (Int.ediv width.bits 8))
  let t : Int := fmod_int (t + 1) 32
  pure (offs, rval, t)

def replicateStepProg (sz : StructureSize) (base : BitVec 64) (acc : AccessDescriptor)
    (_ : Nat) (st : BitVec 64 × Fin 32) (next : BitVec 64 × Fin 32 → Prog) : Prog :=
  replicateProgN sz st.2 (base + st.1) acc
    (next (BitVec.addInt st.1 sz.lane.bytes, nextVectorReg st.2))

def laneStepProg (width : StructureLaneSize) (load : Bool) (index : Nat)
    (base : BitVec 64) (acc : AccessDescriptor)
    (_ : Nat) (st : BitVec 64 × Fin 32) (next : BitVec 64 × Fin 32 → Prog) : Prog :=
  let full : StructureSize := ⟨true, width⟩
  let rest := next (BitVec.addInt st.1 width.bytes, nextVectorReg st.2)
  if load then loadStructureLane full index st.2 (base + st.1) acc rest
  else storeStructureLane full index st.2 (base + st.1) acc rest

def transferLoopProg (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor) (finish : BitVec 64 → Prog) :
    Prog :=
  match format with
  | .lane width index =>
    RangeTransfer.program selem (laneStepProg width load index.val base acc) (0#64, rt)
      (fun st => finish st.1)
  | .replicate sz =>
    RangeTransfer.program selem (replicateStepProg sz base acc) (0#64, rt)
      (fun st => finish st.1)

def formatLaneN {load : Bool} (f : SingleStructureFormat load) : StructureLaneSize :=
  match f with | .lane width _ => width | .replicate sz => sz.lane

noncomputable def transferLoopModel (selem : Nat) (load : Bool)
    (format : SingleStructureFormat load) (rt : Fin 32) (base : BitVec 64)
    (acc : AccessDescriptor) (seed : BitVec 128)
    (element : BitVec (formatLaneN format).bits) : SailM (BitVec 64) :=
  match format with
  | .lane width index => do
    let (offs, _, _) ← RangeTransfer.model selem (laneStepModel width load index.val base acc)
      (0#64, seed, rt.val)
    pure offs
  | .replicate sz => do
    let (_, offs, _) ← RangeTransfer.model selem (replicateStepModel sz base acc)
      (element, 0#64, rt.val)
    pure offs

def singleStructureNProg (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) : Prog :=
  structureBaseProg [4335, 4336, 4337] load rn (structureTag rn post) (fun acc base =>
    transferLoopProg selem load format rt base acc (structureExitProg rn post base))

noncomputable def singleBodyN (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 4335) 64
  let seed ← undefined_bitvector_at (← occLabel 4336) 128
  let element ← undefined_bitvector_at (← occLabel 4337) (formatLaneN format).bits
  let acc ← CreateAccDescASIMD (structureOp load) false (structureTag rn post)
  let base ← vectorBaseModel rn
  let stride ← transferLoopModel selem load format rt base acc seed element
  structureExitModel rn post base stride

noncomputable def singleStructureNModel (selem : Nat) (load : Bool)
    (format : SingleStructureFormat load) (rn : BitVec 5) (post : Option (BitVec 5))
    (rt : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  singleBodyN selem load format rn post rt

noncomputable def singleRawNModel (selem : Nat) (quad load : Bool)
    (format : SingleStructureFormat load) (rn : BitVec 5) (post : Option (BitVec 5))
    (rt : Fin 32) (unused ignoredIndex : Int) : SailM Unit :=
  let m := post.elim unused (fun rm => (rm.toNat : Int))
  match format with
  | .lane width index =>
    execute_aarch64_instrs_memory_vector_single_no_wb (StructureSize.bits ⟨quad, width⟩)
      width.bits index.val m (structureOp load) rn.toNat false false selem rt.val
      (structureTag rn post) post.isSome
  | .replicate sz =>
    execute_aarch64_instrs_memory_vector_single_no_wb sz.bits sz.lane.bits ignoredIndex m
      .MemOp_LOAD rn.toNat false true selem rt.val (structureTag rn post) post.isSome

private theorem int_mod32_fin {t : Int} (h0 : 0 ≤ t) (h32 : t < 32) :
    ((⟨t.toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val : Int) = t := by
  have : t.toNat < 32 := by omega
  simp [Nat.mod_eq_of_lt this]
  omega

private theorem fmod_int_next {t : Int} (h0 : 0 ≤ t) (h32 : t < 32) :
    0 ≤ fmod_int (t + 1) 32 ∧ fmod_int (t + 1) 32 < 32 ∧
      (⟨(fmod_int (t + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
        nextVectorReg ⟨t.toNat % 32, Nat.mod_lt _ (by decide)⟩ := by
  have ht : ∃ n : Fin 32, t = n.val :=
    ⟨⟨t.toNat, by omega⟩, by change t = (t.toNat : Int); omega⟩
  rcases ht with ⟨n, rfl⟩
  revert n
  decide

private def PreservesCfg (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → ReadyBtiStep.ExecutionConfig s.regs →
    ReadyBtiStep.ExecutionConfig t.regs

private theorem testRegs_cfg (c : Regs → Bool) {y n : Prog}
    (hy : PreservesCfg y) (hn : PreservesCfg n) : PreservesCfg (testRegs c y n) := by
  intro s t h cfg
  simp only [testRegs, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get] at h
  split at h
  · exact hy s t h cfg
  · exact hn s t h cfg

private theorem askEL2_cfg {k : Bool → Prog} (hk : ∀ b, PreservesCfg (k b)) :
    PreservesCfg (askEL2 k) := by
  intro s t h cfg
  rw [askEL2_run] at h
  exact hk _ _ _ h (by simpa only [bumpsState_regs] using cfg)

private theorem askHost_cfg {k : Bool → Prog} (hk : ∀ b, PreservesCfg (k b)) :
    PreservesCfg (askHost k) := by
  intro s t h cfg
  rw [askHost_run] at h
  exact hk _ _ _ h (by simpa only [bumpsState_regs] using cfg)

private theorem bump_cfg (site : Nat) {k : Prog} (hk : PreservesCfg k) :
    PreservesCfg (.bump site k) := by
  intro s t h cfg
  rw [run_bump] at h
  exact hk _ _ h (by simpa only [bump_regs] using cfg)

private theorem bumps_cfg (sites : List Nat) {k : Prog} (hk : PreservesCfg k) :
    PreservesCfg (BtiStep.bumps sites k) := by
  intro s t h cfg
  rw [run_bumps] at h
  exact hk _ _ h (by simpa only [bumpsState_regs] using cfg)

private theorem storeWith_cfg (rt : Fin 32) {w : Nat} (value : State → BitVec w)
    (vlen : Regs → Int) : PreservesCfg (SimdReg.storeWith rt value vlen) := by
  intro s t h cfg
  simp only [SimdReg.storeWith, run_choose, run_setRegs, run_done, Undef.run,
    PreSail.undefined_bool_at, PreSail.chooseAt, bind, EStateM.bind, get, getThe,
    MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set, pure, EStateM.pure,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  injection h with _ ht
  subst ht
  rcases cfg with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

private theorem askEL0Mode_cfg {k : Bool → Prog} (hk : ∀ b, PreservesCfg (k b)) :
    PreservesCfg (VectorEnable.askEL0Mode k) := by
  unfold VectorEnable.askEL0Mode
  have hafter : PreservesCfg (testRegs (fun r => featureAt r .FEAT_AA32EL0)
      (.bump 8 (testRegs VectorEnable.el0A32 (k true) (k false))) (k false)) :=
    testRegs_cfg _ (bump_cfg _ (testRegs_cfg _ (hk true) (hk false))) (hk false)
  exact testRegs_cfg _ (bump_cfg _ (bumps_cfg _ hafter)) (bumps_cfg _ hafter)

private theorem queryMode_cfg (stream : Bool) {k : Bool → Prog}
    (hk : ∀ b, PreservesCfg (k b)) : PreservesCfg (VectorEnable.queryMode stream k) := by
  unfold VectorEnable.queryMode
  refine bump_cfg _ (askEL0Mode_cfg fun a32 => ?_)
  cases a32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine askHost_cfg fun host => ?_
    have h3 : PreservesCfg (testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r)
        (k false) (k true)) := testRegs_cfg _ (hk false) (hk true)
    have h2 : PreservesCfg (askEL2 fun active =>
        if active = true then testRegs (VectorEnable.el2Blocked stream) (k false)
          (testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true))
        else testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true)) :=
      askEL2_cfg fun active => by
        cases active
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact h3
        · simp only [↓reduceIte]; exact testRegs_cfg _ (hk false) h3
    cases host
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact testRegs_cfg _ (hk false) h2
    · simp only [↓reduceIte]; exact h2
  · simp only [↓reduceIte]; exact hk false

private theorem vectorSet_ok_execConfig
    [hLQ : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts] (rt : Fin 32)
    {w : Nat} (hw : SimdReg.Width w) (v : BitVec w) (s t : State)
    (done : V_set rt.val w v s = .ok () t) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  rw [writeV_run rt hw (fun _ => v) s cfg] at done
  unfold SimdReg.writeV at done
  have hstore : ∀ b : Bool, PreservesCfg (SimdReg.storeWith rt (fun _ => v)
      (fun r => if b = true then SimdLength.lengthAt r else 128)) :=
    fun b => storeWith_cfg rt _ _
  have bask : PreservesCfg (VectorEnable.askEnabled fun b =>
      SimdReg.storeWith rt (fun _ => v)
        (fun r => if b = true then SimdLength.lengthAt r else 128)) :=
    testRegs_cfg _ (queryMode_cfg true hstore)
      (testRegs_cfg _ (queryMode_cfg false hstore) (hstore false))
  have hls (st : Bool) : PreservesCfg (SimdLength.lengthSetup st (VectorEnable.askEnabled fun b =>
      SimdReg.storeWith rt (fun _ => v)
        (fun r => if b = true then SimdLength.lengthAt r else 128))) := by
    intro a b hrun hc
    rw [hLQ.lengthSetup_run] at hrun
    exact bask _ _ hrun (by simpa only [bumpsState_regs] using hc)
  exact testRegs_cfg _ (hls true) (hls false) s t done cfg

private theorem replicateStep_eq (sz : StructureSize) (base : BitVec 64)
    (acc : AccessDescriptor) (i : Int) (el : BitVec sz.lane.bits) (offs : BitVec 64)
    (rt : Fin 32) (m : BitVec sz.lane.bits × BitVec 64 × Int → SailM Unit) (k : Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (hk : ∀ el' t, ReadyBtiStep.ExecutionConfig t.regs →
      m (el', BitVec.addInt offs sz.lane.bytes, fmod_int (rt.val + 1) 32) t = k.run t) :
    EStateM.bind (replicateStepModel sz base acc i (el, offs, rt.val)) m s =
      (replicateProgN sz rt (base + offs) acc k).run s := by
  have heq : replicateStepModel sz base acc i (el, offs, rt.val) =
      (do let lane ← Mem_read (base + offs) sz.lane.bytes acc
          V_set rt.val sz.bits (repeatedLaneN sz lane)
          pure (lane, BitVec.addInt offs sz.lane.bytes, fmod_int (rt.val + 1) 32)) := by
    obtain ⟨q, lane⟩ := sz
    cases q <;> cases lane <;>
      simp only [replicateStepModel, repeatedLaneN, StructureSize.bits, StructureSize.elements,
        StructureLaneSize.bits, StructureLaneSize.bytes, Nat.reduceMul,
        map_eq_pure_bind, bind_assoc, pure_bind, Sail.BitVec.castWidth_eq] <;> rfl
  rw [heq]
  change ((do let lane ← Mem_read (base + offs) sz.lane.bytes acc
              V_set rt.val sz.bits (repeatedLaneN sz lane)
              pure (lane, BitVec.addInt offs sz.lane.bytes, fmod_int (rt.val + 1) 32)) >>= m) s = _
  simp only [bind_assoc, pure_bind, replicateProgN, run_call, IsaWitness.Std.Call.run,
    Mem.Call.run, thenProg_run, bind, EStateM.bind]
  cases h : Mem_read (base + offs) sz.lane.bytes acc s with
  | error err t => simp only [h]
  | ok lane t =>
    have ht := execConfig_of_readCfg (memRead_readCfg (base + offs) sz.lane.bytes acc s lane t h)
      ready
    simp only [h]
    rw [← writeV_run rt (StructureSize_valid sz) (fun _ => repeatedLaneN sz lane) t ht]
    cases used : V_set rt.val sz.bits (repeatedLaneN sz lane) t with
    | error err out => simp only [used, bind, EStateM.bind]
    | ok _ out =>
      have ho := vectorSet_ok_execConfig rt (StructureSize_valid sz) (repeatedLaneN sz lane) t
        out used ht
      simpa only [used, bind, EStateM.bind, pure, EStateM.pure] using hk lane out ho

private theorem laneStepLoad_eq (width : StructureLaneSize) (index : Nat)
    (hidx : index < (StructureSize.mk true width).elements)
    (base : BitVec 64) (acc : AccessDescriptor) (i : Int) (offs : BitVec 64)
    (rval : BitVec 128) (rt : Fin 32) (m : BitVec 64 × BitVec 128 × Int → SailM Unit) (k : Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (hk : ∀ rval' t, ReadyBtiStep.ExecutionConfig t.regs →
      m (BitVec.addInt offs width.bytes, rval', fmod_int (rt.val + 1) 32) t = k.run t) :
    EStateM.bind (laneStepModel width true index base acc i (offs, rval, rt.val)) m s =
      (loadStructureLane ⟨true, width⟩ index rt (base + offs) acc k).run s := by
  have heq : laneStepModel width true index base acc i (offs, rval, rt.val) =
      (do let v ← loadStructureLaneModel ⟨true, width⟩ index rt.val (base + offs) acc
          pure (BitVec.addInt offs width.bytes, v, fmod_int (rt.val + 1) 32)) := by
    cases width <;>
      simp only [laneStepModel, loadStructureLaneModel, StructureSize.bits,
        StructureLaneSize.bits, StructureLaneSize.bytes, structureOp,
        show (MemOp.MemOp_LOAD == .MemOp_LOAD) = true by decide, ↓reduceIte,
        map_eq_pure_bind, bind_assoc, pure_bind, Sail.BitVec.castWidth_eq] <;> rfl
  rw [heq]
  change ((do let v ← loadStructureLaneModel ⟨true, width⟩ index rt.val (base + offs) acc
              pure (BitVec.addInt offs width.bytes, v, fmod_int (rt.val + 1) 32)) >>= m) s = _
  simp only [bind_assoc, pure_bind]
  exact loadStructureLane_run ⟨true, width⟩ index hidx rt (base + offs) acc _ k s ready
    (fun v t ht => hk v t ht)

private theorem laneStepStore_eq (width : StructureLaneSize) (index : Nat)
    (hidx : index < (StructureSize.mk true width).elements)
    (base : BitVec 64) (acc : AccessDescriptor) (i : Int) (offs : BitVec 64)
    (rval : BitVec 128) (rt : Fin 32) (m : BitVec 64 × BitVec 128 × Int → SailM Unit) (k : Prog)
    (s : State) (hel0 : s.regs.PSTATE.EL = 0#2)
    (hk : ∀ rval' t, t.regs.PSTATE.EL = 0#2 →
      m (BitVec.addInt offs width.bytes, rval', fmod_int (rt.val + 1) 32) t = k.run t) :
    EStateM.bind (laneStepModel width false index base acc i (offs, rval, rt.val)) m s =
      (storeStructureLane ⟨true, width⟩ index rt (base + offs) acc k).run s := by
  let sz : StructureSize := ⟨true, width⟩
  have heq : laneStepModel width false index base acc i (offs, rval, rt.val) =
      (do let v ← V_read rt.val sz.bits
          let lane ← Elem_read v index sz.lane.bits
          Mem_set (base + offs) sz.lane.bytes acc lane
          pure (BitVec.addInt offs width.bytes, v, fmod_int (rt.val + 1) 32)) := by
    cases width <;>
      simp only [laneStepModel, sz, StructureSize.bits, StructureLaneSize.bits,
        StructureLaneSize.bytes, structureOp,
        show (MemOp.MemOp_STORE == .MemOp_LOAD) = false by decide, Bool.false_eq_true, ↓reduceIte,
        map_eq_pure_bind, bind_assoc, pure_bind, Sail.BitVec.castWidth_eq] <;> rfl
  rw [heq]
  change ((do let v ← V_read rt.val sz.bits
              let lane ← Elem_read v index sz.lane.bits
              Mem_set (base + offs) sz.lane.bytes acc lane
              pure (BitVec.addInt offs width.bytes, v, fmod_int (rt.val + 1) 32)) >>= m) s = _
  simp only [bind_assoc, pure_bind, storeStructureLane, run_peek, run_call,
    IsaWitness.Std.Call.run, Mem.Call.run, Bind.bind, EStateM.bind,
    SimdKit.readV_run rt sz.bits (StructureSize_valid sz), structureElemRead_model sz index hidx,
    Pure.pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  cases h : Mem_set (base + offs) sz.lane.bytes acc
      (structureElemRead sz index (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [h]
  | ok u t =>
    cases u
    simpa only [h] using hk _ t (store_ok_el0 (base + offs) sz.lane.bytes acc _ s t h hel0)

private theorem transferLoop_run (selem : Nat) (load : Bool)
    (format : SingleStructureFormat load) (rn : BitVec 5) (post : Option (BitVec 5))
    (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor) (seed : BitVec 128)
    (element : BitVec (formatLaneN format).bits) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (transferLoopModel selem load format rt base acc seed element)
      (structureExitModel rn post base) s =
      (transferLoopProg selem load format rt base acc (structureExitProg rn post base)).run s := by
  have hrt0 : (0 : Int) ≤ (rt.val : Int) := Int.natCast_nonneg rt.val
  have hrt32 : (rt.val : Int) < 32 := Int.ofNat_lt.mpr rt.isLt
  cases format with
  | replicate sz =>
    change ((RangeTransfer.model selem (replicateStepModel sz base acc) (element, 0#64, rt.val) >>=
      fun st => pure st.2.1) >>= structureExitModel rn post base) s = _
    simp only [bind_assoc, pure_bind]
    let proj : BitVec sz.lane.bits × BitVec 64 × Int → BitVec 64 × Fin 32 :=
      fun a => (a.2.1, ⟨a.2.2.toNat % 32, Nat.mod_lt _ (by decide)⟩)
    have hinit : proj (element, 0#64, rt.val) = (0#64, rt) := by
      simp only [proj, Prod.mk.injEq, true_and, Fin.ext_iff, Int.toNat_natCast,
        Nat.mod_eq_of_lt rt.isLt]
    rw [transferLoopProg, ← hinit]
    exact model_run selem (replicateStepModel sz base acc) proj
      (replicateStepProg sz base acc)
      (fun a t => 0 ≤ a.2.2 ∧ a.2.2 < 32 ∧ ReadyBtiStep.ExecutionConfig t.regs)
      (fun i _ a m k t ⟨h0, h32, hcfg⟩ hcont => by
        obtain ⟨el, offs, tv⟩ := a
        let rfin : Fin 32 := ⟨tv.toNat % 32, Nat.mod_lt _ (by decide)⟩
        have htv : (rfin.val : Int) = tv := int_mod32_fin h0 h32
        have hstep := fmod_int_next h0 h32
        have hnext :
            (⟨(fmod_int (rfin.val + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
              nextVectorReg rfin := by rw [htv]; exact hstep.2.2
        change EStateM.bind (replicateStepModel sz base acc i (el, offs, tv)) m t =
          (replicateProgN sz rfin (base + offs) acc
            (k (BitVec.addInt offs sz.lane.bytes, nextVectorReg rfin))).run t
        rw [← htv]
        exact replicateStep_eq sz base acc i el offs rfin m _ t hcfg (fun el' u hu => by
          have hproj : proj (el', BitVec.addInt offs sz.lane.bytes, fmod_int (rfin.val + 1) 32) =
              (BitVec.addInt offs sz.lane.bytes, nextVectorReg rfin) := Prod.ext rfl hnext
          rw [← hproj]
          exact hcont _ u ⟨by rw [htv]; exact hstep.1, by rw [htv]; exact hstep.2.1, hu⟩))
      (element, 0#64, rt.val)
      (fun a => structureExitModel rn post base a.2.1)
      (fun st => structureExitProg rn post base st.1) s
      ⟨hrt0, hrt32, ready⟩
      (fun a t ⟨_, _, hcfg⟩ => structureExit_run rn post base a.2.1 t (fun _ => hcfg.el0))
  | lane width index =>
    change ((RangeTransfer.model selem (laneStepModel width load index.val base acc)
      (0#64, seed, rt.val) >>= fun st => pure st.1) >>= structureExitModel rn post base) s = _
    simp only [bind_assoc, pure_bind]
    let proj : BitVec 64 × BitVec 128 × Int → BitVec 64 × Fin 32 :=
      fun a => (a.1, ⟨a.2.2.toNat % 32, Nat.mod_lt _ (by decide)⟩)
    have hinit : proj (0#64, seed, rt.val) = (0#64, rt) := by
      simp only [proj, Prod.mk.injEq, true_and, Fin.ext_iff, Int.toNat_natCast,
        Nat.mod_eq_of_lt rt.isLt]
    rw [transferLoopProg, ← hinit]
    cases load
    · exact model_run selem (laneStepModel width false index.val base acc) proj
        (laneStepProg width false index.val base acc)
        (fun a t => 0 ≤ a.2.2 ∧ a.2.2 < 32 ∧ t.regs.PSTATE.EL = 0#2)
        (fun i _ a m k t ⟨h0, h32, hel0⟩ hcont => by
          obtain ⟨offs, rval, tv⟩ := a
          let rfin : Fin 32 := ⟨tv.toNat % 32, Nat.mod_lt _ (by decide)⟩
          have htv : (rfin.val : Int) = tv := int_mod32_fin h0 h32
          have hstep := fmod_int_next h0 h32
          have hnext :
              (⟨(fmod_int (rfin.val + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
                nextVectorReg rfin := by rw [htv]; exact hstep.2.2
          change EStateM.bind (laneStepModel width false index.val base acc i (offs, rval, tv)) m
            t = (storeStructureLane ⟨true, width⟩ index.val rfin (base + offs) acc
              (k (BitVec.addInt offs width.bytes, nextVectorReg rfin))).run t
          rw [← htv]
          exact laneStepStore_eq width index.val index.isLt base acc i offs rval rfin m _ t hel0
            (fun rval' u hu => by
              have hproj :
                  proj (BitVec.addInt offs width.bytes, rval', fmod_int (rfin.val + 1) 32) =
                    (BitVec.addInt offs width.bytes, nextVectorReg rfin) := Prod.ext rfl hnext
              rw [← hproj]
              exact hcont _ u ⟨by rw [htv]; exact hstep.1, by rw [htv]; exact hstep.2.1, hu⟩))
        (0#64, seed, rt.val)
        (fun a => structureExitModel rn post base a.1)
        (fun st => structureExitProg rn post base st.1) s
        ⟨hrt0, hrt32, ready.el0⟩
        (fun a t ⟨_, _, hel0⟩ => structureExit_run rn post base a.1 t (fun _ => hel0))
    · exact model_run selem (laneStepModel width true index.val base acc) proj
        (laneStepProg width true index.val base acc)
        (fun a t => 0 ≤ a.2.2 ∧ a.2.2 < 32 ∧ ReadyBtiStep.ExecutionConfig t.regs)
        (fun i _ a m k t ⟨h0, h32, hcfg⟩ hcont => by
          obtain ⟨offs, rval, tv⟩ := a
          let rfin : Fin 32 := ⟨tv.toNat % 32, Nat.mod_lt _ (by decide)⟩
          have htv : (rfin.val : Int) = tv := int_mod32_fin h0 h32
          have hstep := fmod_int_next h0 h32
          have hnext :
              (⟨(fmod_int (rfin.val + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
                nextVectorReg rfin := by rw [htv]; exact hstep.2.2
          change EStateM.bind (laneStepModel width true index.val base acc i (offs, rval, tv)) m
            t = (loadStructureLane ⟨true, width⟩ index.val rfin (base + offs) acc
              (k (BitVec.addInt offs width.bytes, nextVectorReg rfin))).run t
          rw [← htv]
          exact laneStepLoad_eq width index.val index.isLt base acc i offs rval rfin m _ t hcfg
            (fun rval' u hu => by
              have hproj :
                  proj (BitVec.addInt offs width.bytes, rval', fmod_int (rfin.val + 1) 32) =
                    (BitVec.addInt offs width.bytes, nextVectorReg rfin) := Prod.ext rfl hnext
              rw [← hproj]
              exact hcont _ u ⟨by rw [htv]; exact hstep.1, by rw [htv]; exact hstep.2.1, hu⟩))
        (0#64, seed, rt.val)
        (fun a => structureExitModel rn post base a.1)
        (fun st => structureExitProg rn post base st.1) s
        ⟨hrt0, hrt32, ready⟩
        (fun a t ⟨_, _, hcfg⟩ => structureExit_run rn post base a.1 t (fun _ => hcfg.el0))

theorem singleStructureN_run (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) (s : State) (ready : MemReady s) :
    singleStructureNModel selem load format rn post rt s =
      (singleStructureNProg selem load format rn post rt).run s := by
  rw [singleStructureNProg, structureBaseProg,
    ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold singleStructureNModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    let drawn := bumpState 4337 (bumpState 4336 (bumpState 4335 out))
    have same : drawn.regs = out.regs := by simp only [drawn, bump_regs]
    simp only [singleBodyN, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps, List.foldr,
      run_bump, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, Pure.pure, EStateM.pure]
    apply structureAccess_run load rn (structureTag rn post) _ _ drawn
      (structureMemReady_restate ready (same.trans kept))
    intro acc base t kept2
    exact transferLoop_run selem load format rn post rt base acc _ _ t
      (structureConfig t (structureMemReady_restate ready (kept2.trans (same.trans kept))))

private theorem castSeedN (width : Nat) (label : ChoiceLabel) :
    (Sail.BitVec.castWidth <$>
      undefined_bitvector_at label (Sail.Int.toNatChecked (width : Int)) :
      SailM (BitVec width)) = undefined_bitvector_at label width := by
  have hnat : Sail.Int.toNatChecked (width : Int) = width := by simp
  rw [hnat]
  funext s
  simp only [Functor.map, EStateM.map, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure,
    Sail.BitVec.castWidth_eq]

private theorem bounds_selem (selem : Nat) (hselem : 1 ≤ selem) :
    ({ start := (0 : Nat), stop := (Sail.Int.toNatChecked ((selem : Int) - 1) : Nat),
       step := (1 : Int) } : IntRange) = RangeFold.bounds selem := by
  have h : (Sail.Int.toNatChecked ((selem : Int) - 1) : Int) = (selem : Int) - 1 := by
    simp only [Sail.Int.toNatChecked, show (0 : Int) ≤ (selem : Int) - 1 by omega, ↓reduceIte]
    omega
  simp only [RangeFold.bounds, h, Int.ofNat_zero]

theorem singleRawN_eq (selem : Nat) (hselem : 1 ≤ selem) (quad load : Bool)
    (format : SingleStructureFormat load) (rn : BitVec 5) (post : Option (BitVec 5))
    (rt : Fin 32) (unused ignoredIndex : Int) :
    singleRawNModel selem quad load format rn post rt unused ignoredIndex =
      singleStructureNModel selem load format rn post rt := by
  have hb := bounds_selem selem hselem
  have hexit (base stride : BitVec 64) :
      (do
        let active ← readReg Register.SPESampleInFlight
        if active = true then do
          SPESampleSIMDFPLoadStore ()
          if post.isSome = true then do
            let offs ← (if ((post.elim unused (fun rm => (rm.toNat : Int)) != 31) = true)
              then X_read (post.elim unused (fun rm => (rm.toNat : Int))) 64
              else pure stride : SailM (BitVec 64))
            if rn.toNat = 31 then SP_set (base + offs) else X_set rn.toNat 64 (base + offs)
          else pure ()
        else
          if post.isSome = true then do
            let offs ← (if ((post.elim unused (fun rm => (rm.toNat : Int)) != 31) = true)
              then X_read (post.elim unused (fun rm => (rm.toNat : Int))) 64
              else pure stride : SailM (BitVec 64))
            if rn.toNat = 31 then SP_set (base + offs) else X_set rn.toNat 64 (base + offs)
          else pure () : SailM Unit) = structureExitModel rn post base stride := by
    cases post with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, structureExitModel,
        structureSPEModel, bind_pure_unit]
    | some rm =>
      have hne : ((rm.toNat : Int) != 31) = decide (rm.toNat ≠ 31) := by
        apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, decide_eq_true_eq]; omega
      simp only [Option.isSome_some, Option.elim, hne, ↓reduceIte, structureExitModel,
        structureSPEModel, structurePostUpdateModel, structureWriteBaseModel, beq_iff_eq,
        bind_assoc]
      congr 1; funext active
      cases active <;> by_cases fixed : rm.toNat = 31 <;> simp [fixed]
  cases format with
  | lane width index =>
    have hloop (base : BitVec 64) (acc : AccessDescriptor) (rval : BitVec 128) :
        forIn (m := SailM)
          ({ start := (0 : Nat), stop := (Sail.Int.toNatChecked ((selem : Int) - 1) : Nat),
             step := (1 : Int) } : IntRange)
          (Zeros (n := 64), rval, (rt.val : Int))
          (fun _ __s =>
            V_read __s.2.2 128 >>= fun w__3 =>
            ((if BEq.beq (structureOp load) MemOp.MemOp_LOAD then do
                let w__4 ← (Sail.BitVec.castWidth <$>
                  Mem_read (base + __s.1) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc :
                  SailM (BitVec (width.bits / 8 * 8)))
                let w__5 ← (Sail.BitVec.castWidth <$>
                  Elem_set w__3 index.val width.bits (Sail.BitVec.castWidth w__4) :
                  SailM (BitVec 128))
                V_set __s.2.2 128 w__5
                pure w__5
              else do
                let w__6 ← (Sail.BitVec.castWidth <$> Elem_read w__3 index.val width.bits :
                  SailM (BitVec (Sail.Int.toNatChecked
                    (Sail.Int.toNatChecked (Int.ediv width.bits 8)) * 8)))
                Mem_set (base + __s.1) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc
                  (Sail.BitVec.castWidth w__6)
                pure w__3) : SailM (BitVec 128)) >>= fun rval =>
            pure (ForInStep.yield
              (BitVec.addInt __s.1 (Sail.Int.toNatChecked (Int.ediv width.bits 8)),
               rval, fmod_int (__s.2.2 + 1) 32))) =
        RangeTransfer.model selem (laneStepModel width load index.val base acc)
          (0#64, rval, (rt.val : Int)) := by
      unfold RangeTransfer.model
      rw [hb]
      congr 1
      funext i a
      cases load <;>
        simp only [laneStepModel, structureOp,
          show (MemOp.MemOp_LOAD == .MemOp_LOAD) = true by decide,
          show (MemOp.MemOp_STORE == .MemOp_LOAD) = false by decide,
          Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind]
    simp only [singleRawNModel, execute_aarch64_instrs_memory_vector_single_no_wb,
      singleStructureNModel, singleBodyN, transferLoopModel, formatLaneN, castSeedN,
      vectorBaseModel, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, beq_iff_eq, hloop]
    repeat (apply congrArg; funext _)
    exact hexit _ _
  | replicate sz =>
    have hloop (base : BitVec 64) (acc : AccessDescriptor) (element : BitVec sz.lane.bits) :
        forIn (m := SailM)
          ({ start := (0 : Nat), stop := (Sail.Int.toNatChecked ((selem : Int) - 1) : Nat),
             step := (1 : Int) } : IntRange)
          (element, Zeros (n := 64), (rt.val : Int))
          (fun _ __s => do
            let w__2 ← (Sail.BitVec.castWidth <$>
              Mem_read (base + __s.2.1) (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8)) acc :
              SailM (BitVec (sz.lane.bits / 8 * 8)))
            V_set __s.2.2 sz.bits
              (Sail.BitVec.castWidth (BitVec.replicateBits
                (Sail.BitVec.castWidth w__2 : BitVec sz.lane.bits)
                (Sail.Int.toNatChecked (Int.ediv sz.bits sz.lane.bits))))
            pure (ForInStep.yield ((Sail.BitVec.castWidth w__2 : BitVec sz.lane.bits),
              BitVec.addInt __s.2.1 (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8)),
              fmod_int (__s.2.2 + 1) 32))) =
        RangeTransfer.model selem (replicateStepModel sz base acc)
          (element, 0#64, (rt.val : Int)) := by
      unfold RangeTransfer.model
      rw [hb]
      congr 1
      funext i a
      simp only [replicateStepModel, map_eq_pure_bind, bind_assoc, pure_bind]
    simp only [singleRawNModel, execute_aarch64_instrs_memory_vector_single_no_wb,
      singleStructureNModel, singleBodyN, transferLoopModel, formatLaneN, castSeedN,
      vectorBaseModel, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind, beq_iff_eq, hloop]
    repeat (apply congrArg; funext _)
    exact hexit _ _

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleKit
