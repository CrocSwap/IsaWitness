/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public import IsaWitness.Std.Kit.RangedBtiStep

public section

/-! Exact multi-element (`selem ≥ 1`) single-structure ASIMD load/store lowering. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.LdstKit

private theorem int_mod32_fin {t : Int} (h0 : 0 ≤ t) (h32 : t < 32) :
    ((⟨t.toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32).val : Int) = t := by
  have : t.toNat < 32 := by omega
  simp [Nat.mod_eq_of_lt this]
  omega

private theorem fmod_int_next {t : Int} (h0 : 0 ≤ t) (h32 : t < 32) :
    0 ≤ fmod_int (t + 1) 32 ∧ fmod_int (t + 1) 32 < 32 ∧
      (⟨(fmod_int (t + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
        nextVectorReg ⟨t.toNat % 32, Nat.mod_lt _ (by decide)⟩ := by
  have ht : ∃ n : Fin 32, t = n.val := ⟨⟨t.toNat, by omega⟩, by change t = (t.toNat : Int); omega⟩
  rcases ht with ⟨n, rfl⟩
  revert n
  decide

private theorem replicateStep_eq (sz : StructureSize) (base : BitVec 64) (acc : AccessDescriptor)
    (i : Int) (el : BitVec sz.lane.bits) (offs : BitVec 64) (rt : Fin 32)
    (m : BitVec sz.lane.bits × BitVec 64 × Int → SailM Unit) (k : Prog) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs)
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
  simp only [bind_assoc, pure_bind, replicateProgN, Prog.run_call, Call.run, Mem.Call.run, Prog.thenProg_run,
    bind, EStateM.bind]
  cases h : Mem_read (base + offs) sz.lane.bytes acc s with
  | error err t => simp only [h]
  | ok lane t =>
    have ht := read_ok_execConfig (.mem (.read (base + offs) sz.lane.bytes acc)) (Or.inl rfl) s lane t h ready
    simp only [h]
    rw [← SimdReg.writeV_run rt sz.valid (fun _ => repeatedLaneN sz lane) t ht]
    cases used : V_set rt.val sz.bits (repeatedLaneN sz lane) t with
    | error err out => simp only [used, bind, EStateM.bind]
    | ok _ out =>
      have ho := vectorSet_ok_execConfig rt.val sz.bits (repeatedLaneN sz lane) t out used ht
      simpa only [used, bind, EStateM.bind, pure, EStateM.pure] using hk lane out ho

private theorem laneStepLoad_eq (width : StructureLaneSize) (index : Nat)
    (hidx : index < (StructureSize.mk true width).elements)
    (base : BitVec 64) (acc : AccessDescriptor) (i : Int) (offs : BitVec 64) (rval : BitVec 128) (rt : Fin 32)
    (m : BitVec 64 × BitVec 128 × Int → SailM Unit) (k : Prog) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (hk : ∀ rval' t, ReadyBtiStep.ExecutionConfig t.regs →
      m (BitVec.addInt offs width.bytes, rval', fmod_int (rt.val + 1) 32) t = k.run t) :
    EStateM.bind (laneStepModel width true index base acc i (offs, rval, rt.val)) m s =
      (loadStructureLane ⟨true, width⟩ index rt (base + offs) acc k).run s := by
  have heq : laneStepModel width true index base acc i (offs, rval, rt.val) =
      (do let v ← loadStructureLaneModel ⟨true, width⟩ index rt.val (base + offs) acc
          pure (BitVec.addInt offs width.bytes, v, fmod_int (rt.val + 1) 32)) := by
    cases width <;>
      simp only [laneStepModel, loadStructureLaneModel, StructureSize.bits, StructureLaneSize.bits,
        StructureLaneSize.bytes, structureOp,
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
    (base : BitVec 64) (acc : AccessDescriptor) (i : Int) (offs : BitVec 64) (rval : BitVec 128) (rt : Fin 32)
    (m : BitVec 64 × BitVec 128 × Int → SailM Unit) (k : Prog) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2)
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
      simp only [laneStepModel, sz, StructureSize.bits, StructureLaneSize.bits, StructureLaneSize.bytes, structureOp,
        show (MemOp.MemOp_STORE == .MemOp_LOAD) = false by decide, Bool.false_eq_true, ↓reduceIte,
        map_eq_pure_bind, bind_assoc, pure_bind, Sail.BitVec.castWidth_eq] <;> rfl
  rw [heq]
  change ((do let v ← V_read rt.val sz.bits
              let lane ← Elem_read v index sz.lane.bits
              Mem_set (base + offs) sz.lane.bytes acc lane
              pure (BitVec.addInt offs width.bytes, v, fmod_int (rt.val + 1) 32)) >>= m) s = _
  simp only [bind_assoc, pure_bind, storeStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
    Bind.bind, EStateM.bind, SimdReg.readV_run rt sz.bits sz.valid, structureElemRead_model sz index hidx,
    Pure.pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  cases h : Mem_set (base + offs) sz.lane.bytes acc
      (structureElemRead sz index (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [h]
  | ok u t =>
    cases u
    simpa only [h] using hk _ t (store_ok_el0 (base + offs) sz.lane.bytes acc _ s t h hel0)

private theorem transferLoop_run (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor)
    (seed : BitVec 128) (element : BitVec (formatLaneN format).bits)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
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
      simp only [proj, Prod.mk.injEq, true_and, Fin.ext_iff, Int.toNat_natCast, Nat.mod_eq_of_lt rt.isLt]
    rw [transferLoopProg, ← hinit]
    exact RangeTransfer.model_run selem (replicateStepModel sz base acc) proj
      (replicateStepProg sz base acc)
      (fun a t => 0 ≤ a.2.2 ∧ a.2.2 < 32 ∧ ReadyBtiStep.ExecutionConfig t.regs)
      (fun i _ a m k t ⟨h0, h32, hcfg⟩ hcont => by
        obtain ⟨el, offs, tv⟩ := a
        let rfin : Fin 32 := ⟨tv.toNat % 32, Nat.mod_lt _ (by decide)⟩
        have htv : (rfin.val : Int) = tv := int_mod32_fin h0 h32
        have hstep := fmod_int_next h0 h32
        have hnext : (⟨(fmod_int (rfin.val + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
            nextVectorReg rfin := by rw [htv]; exact hstep.2.2
        change EStateM.bind (replicateStepModel sz base acc i (el, offs, tv)) m t =
          (replicateProgN sz rfin (base + offs) acc (k (BitVec.addInt offs sz.lane.bytes, nextVectorReg rfin))).run t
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
    change ((RangeTransfer.model selem (laneStepModel width load index.val base acc) (0#64, seed, rt.val) >>=
      fun st => pure st.1) >>= structureExitModel rn post base) s = _
    simp only [bind_assoc, pure_bind]
    let proj : BitVec 64 × BitVec 128 × Int → BitVec 64 × Fin 32 :=
      fun a => (a.1, ⟨a.2.2.toNat % 32, Nat.mod_lt _ (by decide)⟩)
    have hinit : proj (0#64, seed, rt.val) = (0#64, rt) := by
      simp only [proj, Prod.mk.injEq, true_and, Fin.ext_iff, Int.toNat_natCast, Nat.mod_eq_of_lt rt.isLt]
    rw [transferLoopProg, ← hinit]
    cases load
    · exact RangeTransfer.model_run selem (laneStepModel width false index.val base acc) proj
        (laneStepProg width false index.val base acc)
        (fun a t => 0 ≤ a.2.2 ∧ a.2.2 < 32 ∧ t.regs.PSTATE.EL = 0#2)
        (fun i _ a m k t ⟨h0, h32, hel0⟩ hcont => by
          obtain ⟨offs, rval, tv⟩ := a
          let rfin : Fin 32 := ⟨tv.toNat % 32, Nat.mod_lt _ (by decide)⟩
          have htv : (rfin.val : Int) = tv := int_mod32_fin h0 h32
          have hstep := fmod_int_next h0 h32
          have hnext : (⟨(fmod_int (rfin.val + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
              nextVectorReg rfin := by rw [htv]; exact hstep.2.2
          change EStateM.bind (laneStepModel width false index.val base acc i (offs, rval, tv)) m t =
            (storeStructureLane ⟨true, width⟩ index.val rfin (base + offs) acc
              (k (BitVec.addInt offs width.bytes, nextVectorReg rfin))).run t
          rw [← htv]
          exact laneStepStore_eq width index.val index.isLt base acc i offs rval rfin m _ t hel0
            (fun rval' u hu => by
              have hproj : proj (BitVec.addInt offs width.bytes, rval', fmod_int (rfin.val + 1) 32) =
                  (BitVec.addInt offs width.bytes, nextVectorReg rfin) := Prod.ext rfl hnext
              rw [← hproj]
              exact hcont _ u ⟨by rw [htv]; exact hstep.1, by rw [htv]; exact hstep.2.1, hu⟩))
        (0#64, seed, rt.val)
        (fun a => structureExitModel rn post base a.1)
        (fun st => structureExitProg rn post base st.1) s
        ⟨hrt0, hrt32, ready.el0⟩
        (fun a t ⟨_, _, hel0⟩ => structureExit_run rn post base a.1 t (fun _ => hel0))
    · exact RangeTransfer.model_run selem (laneStepModel width true index.val base acc) proj
        (laneStepProg width true index.val base acc)
        (fun a t => 0 ≤ a.2.2 ∧ a.2.2 < 32 ∧ ReadyBtiStep.ExecutionConfig t.regs)
        (fun i _ a m k t ⟨h0, h32, hcfg⟩ hcont => by
          obtain ⟨offs, rval, tv⟩ := a
          let rfin : Fin 32 := ⟨tv.toNat % 32, Nat.mod_lt _ (by decide)⟩
          have htv : (rfin.val : Int) = tv := int_mod32_fin h0 h32
          have hstep := fmod_int_next h0 h32
          have hnext : (⟨(fmod_int (rfin.val + 1) 32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) =
              nextVectorReg rfin := by rw [htv]; exact hstep.2.2
          change EStateM.bind (laneStepModel width true index.val base acc i (offs, rval, tv)) m t =
            (loadStructureLane ⟨true, width⟩ index.val rfin (base + offs) acc
              (k (BitVec.addInt offs width.bytes, nextVectorReg rfin))).run t
          rw [← htv]
          exact laneStepLoad_eq width index.val index.isLt base acc i offs rval rfin m _ t hcfg
            (fun rval' u hu => by
              have hproj : proj (BitVec.addInt offs width.bytes, rval', fmod_int (rfin.val + 1) 32) =
                  (BitVec.addInt offs width.bytes, nextVectorReg rfin) := Prod.ext rfl hnext
              rw [← hproj]
              exact hcont _ u ⟨by rw [htv]; exact hstep.1, by rw [htv]; exact hstep.2.1, hu⟩))
        (0#64, seed, rt.val)
        (fun a => structureExitModel rn post base a.1)
        (fun st => structureExitProg rn post base st.1) s
        ⟨hrt0, hrt32, ready⟩
        (fun a t ⟨_, _, hcfg⟩ => structureExit_run rn post base a.1 t (fun _ => hcfg.el0))

private theorem singleBodyN_run (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) (s : State) (ready : MemReady s) :
    singleBodyN selem load format rn post rt s =
      (BtiStep.bumps [4335, 4336, 4337] <| accASIMDProg (structureOp load) false (structureTag rn post)
        (fun acc => baseProg rn fun base =>
          transferLoopProg selem load format rt base acc (structureExitProg rn post base))).run s := by
  let drawn := bumpState 4337 (bumpState 4336 (bumpState 4335 s))
  have same : drawn.regs = s.regs := by simp only [drawn, bump_regs]
  simp only [singleBodyN, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps, List.foldr,
    Prog.run_bump, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, Pure.pure, EStateM.pure]
  apply structureAccess_run load rn (structureTag rn post) _ _ drawn (structureMemReady_restate ready same)
  intro acc base t kept
  exact transferLoop_run selem load format rn post rt base acc _ _ t
    (structureConfig t (structureMemReady_restate ready (kept.trans same)))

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
    exact singleBodyN_run selem load format rn post rt out (structureMemReady_restate ready kept)

private theorem castSeedN (width : Nat) (label : ChoiceLabel) :
    (Sail.BitVec.castWidth <$> undefined_bitvector_at label (Sail.Int.toNatChecked (width : Int)) :
      SailM (BitVec width)) = undefined_bitvector_at label width := by
  have hnat : Sail.Int.toNatChecked (width : Int) = width := by simp
  rw [hnat]
  funext s
  simp only [Functor.map, EStateM.map, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure,
    Sail.BitVec.castWidth_eq]

private theorem bounds_selem (selem : Nat) (hselem : 1 ≤ selem) :
    ({ start := (0 : Nat), stop := (Sail.Int.toNatChecked ((selem : Int) - 1) : Nat), step := (1 : Int) } : IntRange) =
      RangeFold.bounds selem := by
  have h : (Sail.Int.toNatChecked ((selem : Int) - 1) : Int) = (selem : Int) - 1 := by
    simp only [Sail.Int.toNatChecked, show (0 : Int) ≤ (selem : Int) - 1 by omega, ↓reduceIte]
    omega
  simp only [RangeFold.bounds, h, Int.ofNat_zero]

private theorem rawFinishN_eq (rn : BitVec 5) (post : Option (BitVec 5)) (unused : Int) :
    rawFinishN rn.toNat (post.elim unused (fun rm => rm.toNat)) post.isSome =
      structureExitModel rn post := by
  funext base stride
  cases post with
  | none =>
    simp only [rawFinishN, structureExitModel, structureSPEModel, Option.isSome_none, Option.elim,
      Bool.false_eq_true, ↓reduceIte, bind_pure_unit]
  | some rm =>
    rw [← structurePostExit_syntax]
    simp only [rawFinishN, Option.isSome_some, Option.elim, Bool.true_eq, ↓reduceIte, bind_assoc] <;> rfl

private theorem rawPrefixN_exact (selem datasize esize : Nat) (index unused : Int) (memop : MemOp)
    (rn : BitVec 5) (replicate : Bool) (rt : Fin 32) (post : Option (BitVec 5)) :
    execute_aarch64_instrs_memory_vector_single_no_wb datasize esize index
      (post.elim unused (fun rm => rm.toNat)) memop rn.toNat false replicate selem rt.val
      (structureTag rn post) post.isSome =
    rawPrefixN selem datasize esize index memop rn.toNat replicate rt.val (structureTag rn post)
      (structureExitModel rn post) := by
  rw [← rawFinishN_eq rn post unused]
  rfl

theorem singleRawN_eq (selem : Nat) (hselem : 1 ≤ selem) (quad load : Bool)
    (format : SingleStructureFormat load) (rn : BitVec 5) (post : Option (BitVec 5))
    (rt : Fin 32) (unused ignoredIndex : Int) :
    singleRawNModel selem quad load format rn post rt unused ignoredIndex =
      singleStructureNModel selem load format rn post rt := by
  have hb := bounds_selem selem hselem
  cases format with
  | lane width index =>
    have hloop (base : BitVec 64) (acc : AccessDescriptor) (rval : BitVec 128) :
        forIn (m := SailM)
          ({ start := (0 : Nat), stop := (Sail.Int.toNatChecked ((selem : Int) - 1) : Nat), step := (1 : Int) } : IntRange)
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
                  SailM (BitVec (Sail.Int.toNatChecked (Sail.Int.toNatChecked (Int.ediv width.bits 8)) * 8)))
                Mem_set (base + __s.1) (Sail.Int.toNatChecked (Int.ediv width.bits 8)) acc (Sail.BitVec.castWidth w__6)
                pure w__3) : SailM (BitVec 128)) >>= fun rval =>
            pure (ForInStep.yield (BitVec.addInt __s.1 (Sail.Int.toNatChecked (Int.ediv width.bits 8)),
              rval, fmod_int (__s.2.2 + 1) 32))) =
        RangeTransfer.model selem (laneStepModel width load index.val base acc) (0#64, rval, (rt.val : Int)) := by
      unfold RangeTransfer.model
      rw [hb]
      congr 1
      funext i a
      cases load <;>
        simp only [laneStepModel, structureOp,
          show (MemOp.MemOp_LOAD == .MemOp_LOAD) = true by decide,
          show (MemOp.MemOp_STORE == .MemOp_LOAD) = false by decide,
          Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind]
    simp only [singleRawNModel, rawPrefixN_exact, rawPrefixN, singleStructureNModel, singleBodyN,
      transferLoopModel, formatLaneN, castSeedN, vectorBaseModel,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, beq_iff_eq, hloop]
  | replicate sz =>
    have hloop (base : BitVec 64) (acc : AccessDescriptor) (element : BitVec sz.lane.bits) :
        forIn (m := SailM)
          ({ start := (0 : Nat), stop := (Sail.Int.toNatChecked ((selem : Int) - 1) : Nat), step := (1 : Int) } : IntRange)
          (element, Zeros (n := 64), (rt.val : Int))
          (fun _ __s => do
            let w__2 ← (Sail.BitVec.castWidth <$>
              Mem_read (base + __s.2.1) (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8)) acc :
              SailM (BitVec (sz.lane.bits / 8 * 8)))
            V_set __s.2.2 sz.bits
              (Sail.BitVec.castWidth (BitVec.replicateBits (Sail.BitVec.castWidth w__2 : BitVec sz.lane.bits)
                (Sail.Int.toNatChecked (Int.ediv sz.bits sz.lane.bits))))
            pure (ForInStep.yield ((Sail.BitVec.castWidth w__2 : BitVec sz.lane.bits),
              BitVec.addInt __s.2.1 (Sail.Int.toNatChecked (Int.ediv sz.lane.bits 8)),
              fmod_int (__s.2.2 + 1) 32))) =
        RangeTransfer.model selem (replicateStepModel sz base acc) (element, 0#64, (rt.val : Int)) := by
      unfold RangeTransfer.model
      rw [hb]
      congr 1
      funext i a
      simp only [replicateStepModel, map_eq_pure_bind, bind_assoc, pure_bind]
    simp only [singleRawNModel, rawPrefixN_exact, rawPrefixN, singleStructureNModel, singleBodyN,
      transferLoopModel, formatLaneN, castSeedN, vectorBaseModel,
      Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind, beq_iff_eq, hloop]

theorem singleStructureN_reads (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    (singleStructureNProg selem load format rn post rt).Reads vectorMemoryReads := by
  apply structureBase_reads
  intro acc base
  have finish := structureExit_reads rn post base
  cases format with
  | lane width index =>
    exact RangeTransfer.program_property (fun p => p.Reads vectorMemoryReads) selem
      (laneStepProg width load index.val base acc) (0#64, rt) (fun st => structureExitProg rn post base st.1)
      (fun _ st k hk => by
        cases load
        · exact .peek (readVectorState st.2 128) (fun _ => .call (by intros; rfl) (fun _ => hk _))
        · exact .peek (readVectorState st.2 128) (fun current => .call (by intros; rfl) (fun lane =>
            Prog.thenProg_reads (vectorWrite_reads st.2 (structureElemPut ⟨true, width⟩ index.val current lane)) (hk _))))
      (fun st => finish st.1)
  | replicate sz =>
    exact RangeTransfer.program_property (fun p => p.Reads vectorMemoryReads) selem
      (replicateStepProg sz base acc) (0#64, rt) (fun st => structureExitProg rn post base st.1)
      (fun _ st k hk => .call (by intros; rfl) (fun lane =>
        Prog.thenProg_reads (vectorWrite_reads st.2 (repeatedLaneN sz lane)) (hk _)))
      (fun st => finish st.1)

theorem singleStructureN_effects (selem : Nat) (load : Bool) (format : SingleStructureFormat load)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    StructureEffectsAt load post.isSome (singleStructureNProg selem load format rn post rt) := by
  have writesZ (r : Fin 32) : Loc.z r ∈ structureWrites true post.isSome := by
    cases post <;> exact List.mem_append_left _ (by simp [vectorWrites])
  apply structureBase_effects
  intro acc base
  have finish := structureExit_effects load rn post base
  have write (r : Fin 32) {n : Nat} (v : BitVec n) :
      StructureEffectsAt true post.isSome (SimdReg.writeV r fun _ => v) :=
    SimdReg.writeV_effects r _ (writesZ r) (by decide)
  have append (p q : Prog) (hp : StructureEffectsAt true post.isSome p)
      (hq : StructureEffectsAt true post.isSome q) : StructureEffectsAt true post.isSome (p.thenProg q) :=
    ⟨Prog.thenProg_writes hp.writes hq.writes, Prog.thenProg_calls hp.calls hq.calls,
      Prog.thenProg_choiceSites hp.choices hq.choices⟩
  cases format with
  | lane width index =>
    exact RangeTransfer.program_property (StructureEffectsAt load post.isSome) selem
      (laneStepProg width load index.val base acc) (0#64, rt) (fun st => structureExitProg rn post base st.1)
      (fun _ st k hk => by
        cases load
        · exact .peek (fun _ => .call (fun _ => (by decide : CallKind.write ∈ structureCalls false)) (fun _ => hk _))
        · exact .peek (fun current => .call (fun _ => (by decide : CallKind.read ∈ structureCalls true)) (fun lane =>
            append _ _ (write st.2 (structureElemPut ⟨true, width⟩ index.val current lane)) (hk _))))
      (fun st => finish st.1)
  | replicate sz =>
    exact RangeTransfer.program_property (StructureEffectsAt true post.isSome) selem
      (replicateStepProg sz base acc) (0#64, rt) (fun st => structureExitProg rn post base st.1)
      (fun _ st k hk => .call (fun _ => (by decide : CallKind.read ∈ structureCalls true)) (fun lane =>
        append _ _ (write st.2 (repeatedLaneN sz lane)) (hk _)))
      (fun st => finish st.1)

/-- Step theorem for ranged (`seeFloor = some floor`) memory forms. -/
theorem rangedMemStep {F : Type} {f : Form} {E : BtiStep.ExecSpec F} {ks : List Nat}
    {enc : F → BitVec 32} {em ei eo floor hidx hfl} {body : F → SailM Unit}
    (hdec : RangedBtiStep.DecodeEq enc body f ks) (hexec : MemStep.ExecEqM body E) :
    StepTheorem (RangedBtiStep.spec (f := f) E ks enc em ei eo floor hidx hfl) := by
  intro c hc real _ x pc s ready hctx
  change c ∈ BtiStep.cases E f.seeIndex ks at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · have hbti : featureAt s.regs .FEAT_BTI = false := by
      have := hctx _ (List.Mem.head _); simpa [Atom.holds] using this
    change __DecodeA64 (real := real) pc (enc x) s = _
    rw [hdec real x pc s ready]
    simp only [BtiStep.caseOff, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
    have hm := memReady_decode f.seeIndex ks (memReady_of ready)
    generalize hs2 : BtiStep.bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2 at hm
    have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, BtiStep.bumpsState_regs]; exact hbti
    simp only [EStateM.bind, eod_off s2 hb2]
    exact hexec x _ hm
  rcases List.mem_cons.1 hc with rfl | hc
  · have hbti : featureAt s.regs .FEAT_BTI = true := by
      have := hctx _ (List.Mem.head _); simpa [Atom.holds] using this
    change __DecodeA64 (real := real) pc (enc x) s = _
    rw [hdec real x pc s ready]
    simp only [BtiStep.caseOn, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, Prog.run_test]
    have hm := memReady_decode f.seeIndex ks (memReady_of ready)
    generalize hs2 : BtiStep.bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2 at hm
    have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, BtiStep.bumpsState_regs]; exact hbti
    simp only [EStateM.bind, eod_on_btc s2 hb2 hm.nRW hm.aa64el0, btc_run s2 hb2 hm.nRW hm.aa64el0]
    cases hb : btiFault s2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hexec x _ hm
    · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
      obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
      rw [he]
  cases hc


end IsaWitness.Std.LdstKit
