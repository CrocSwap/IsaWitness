/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` RBIT, ADDP (vec/scalar), ADDV (4 forms; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithRbitAddp

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal

private def PreservesRegs (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

private theorem done_preserves : PreservesRegs .done := by
  intro s t h; cases h; rfl

private theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem run_bumps (ks : List Nat) (p : Prog) (s : State) :
    (BtiStep.bumps ks p).run s = p.run (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem testRegs_preserves (c : Regs → Bool) {p q : Prog}
    (hp : PreservesRegs p) (hq : PreservesRegs q) : PreservesRegs (testRegs c p q) := by
  intro s t h
  cases hc : c s.regs
  · exact hq s t (by simpa only [testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hc, Bool.false_eq_true, ↓reduceIte] using h)
  · exact hp s t (by simpa only [testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hc, ↓reduceIte] using h)

private theorem askEL2_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askEL2 k) := by
  intro s t hrun
  rw [hSA.askEL2_run] at hrun
  exact (h _ _ _ hrun).trans (bumpsState_regs _ _)

private theorem askHost_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askHost k) := by
  intro s t hrun
  rw [hSA.askHost_run] at hrun
  exact (h _ _ _ hrun).trans (bumpsState_regs _ _)

private theorem askFullA64_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askFullA64 k) := by
  unfold askFullA64
  apply testRegs_preserves _ _ (h false)
  have h3 : PreservesRegs (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) :=
    testRegs_preserves _ (h true) (h false)
  have h2 : PreservesRegs (askEL2 fun enabled => if enabled then
      testRegs fullA64El2 (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) (k
          false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) := by
    apply askEL2_preserves; intro b; cases b
    · exact h3
    · exact testRegs_preserves _ h3 (h false)
  apply askHost_preserves; intro b; cases b
  · exact testRegs_preserves _ h2 (h false)
  · exact h2

private theorem enterStreamingTrap_preserves (el : BitVec 2) : PreservesRegs (enterStreamingTrap
    el) := by
  intro s t h
  simp only [enterStreamingTrap, Prog.run, bind, EStateM.bind, Call.run, Exc.run] at h
  repeat (split at h <;> try cases h)
  rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ htake
  obtain ⟨_, _, he⟩ := (hAE.ae_take el _ _ 0).err _
  rw [he] at htake; cases htake

private theorem checkAdvSimd_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have he := hSA.checkAdvSimd_run .done s h0 h32 h64
  have hrun : (checkFpen (checkStreaming .done)).run s = .ok () t := by
    change (checkAdvSimd .done).run s = .ok () t
    rw [← he]; simp [EStateM.bind, h, Prog.run, pure, EStateM.pure]
  rw [← hSA.checkFpen_run _ s h0 h32 h64] at hrun
  cases hf : AArch64_CheckFPEnabled () s with
  | error e u => simp only [EStateM.bind, hf] at hrun; cases hrun
  | ok _ u =>
    simp only [EStateM.bind, hf] at hrun
    have hu := hSA.checkFPEnabled_regs s u h0 h32 h64 hf
    have hst : PreservesRegs streamingTrap :=
      askEL2_preserves (fun b => by
        cases b
        · exact enterStreamingTrap_preserves EL1
        · exact testRegs_preserves _ (enterStreamingTrap_preserves EL2)
            (enterStreamingTrap_preserves EL1))
    have hcs : PreservesRegs (checkStreaming .done) :=
      testRegs_preserves _ (askFullA64_preserves (fun b => by
        cases b
        · exact hst
        · exact done_preserves)) done_preserves
    exact (hcs u t hrun).trans hu

namespace ReversalBit
def step {w : Nat} (src : BitVec w) (i : Nat) (v : BitVec w) : BitVec w :=
  Sail.BitVec.update v (w - 1 - i) (BitVec.ofBool (src.getLsbD i))
theorem get_update {w dst i : Nat} (old : BitVec w) (b : Bool) (hi : i < w) :
    (Sail.BitVec.update old dst (BitVec.ofBool b)).getLsbD i = if i = dst then b else old.getLsbD
        i := by
  by_cases he : i = dst
  · subst dst
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, hi,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool]
  · have hn : ¬ i - dst < 1 ∨ i < dst := by omega
    rcases hn with hn | hn
    · have h0 : i - dst ≠ 0 := by omega
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, hi,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool, he, hn, h0]
    · simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, hi,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool, he, hn]

-- CORE: the bit update fold covers every destination and the initial value is overwritten.
theorem fold_reverse {w : Nat} (src init : BitVec w) :
    (List.range w).foldl (fun v i => step src i v) init = src.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hr : ∀ (indices : List Nat) (v : BitVec w), (∀ k ∈ indices, k < w) →
      ((indices.foldl (fun v k => step src k v) v).getLsbD i) =
        if w - 1 - i ∈ indices then src.getLsbD (w - 1 - i) else v.getLsbD i := by
    intro indices
    induction indices with
    | nil => simp
    | cons k ks ih =>
      intro v within
      rw [List.foldl_cons, ih _ (fun j hj => within j (List.mem_cons_of_mem _ hj))]
      have hk := within k (List.Mem.head _)
      have he : i = w - 1 - k ↔ w - 1 - i = k := by omega
      simp only [step, get_update _ _ hi, List.mem_cons, he]
      by_cases hm : w - 1 - i ∈ ks <;> by_cases hd : w - 1 - i = k <;> simp [hm, hd]
  rw [hr _ _ (fun _ h => List.mem_range.mp h), BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  have hm : w - 1 - i ∈ List.range w := List.mem_range.mpr (by omega)
  simp [hi, hm]

theorem bitLoop_run {w : Nat} (src init : BitVec w) (s : State) :
    (forIn (m := SailM) (RangeFold.bounds w) init (fun i v =>
      pure (.yield (Sail.BitVec.update v (Sail.Int.toNatChecked (((w : Int) - 1) - i))
        (ArmFull.Functions.Bit (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src
            (Sail.Int.toNatChecked i)]))))))) s =
      .ok src.reverse s := by
  rw [v10RangeFoldRunN w _ (step src)]
  · rw [← List.range_eq_range', fold_reverse]
  · intro i hi v st
    have hi0 : 0 ≤ (i : Int) := by omega
    have hi_eq : Sail.Int.toNatChecked (i : Int) = i := by
      rw [Sail.Int.toNatChecked, ite_eq_left hi0]
      rfl
    erw [hi_eq]
    have hn : 0 ≤ ((w : Int) - 1) - (i : Int) := by omega
    have hp : (((w : Int) - 1) - (i : Int)) = ((w - 1 - i : Nat) : Int) := by omega
    have hb (b : Bool) : ArmFull.Functions.Bit (BitVec.ofBool b) = BitVec.ofBool b := by cases b
        <;> rfl
    simp only [Sail.Int.toNatChecked, Int.toNatChecked, hn, ↓reduceIte, hp, Int.toNat_natCast,
      hi0, Int.natCast_nonneg, IsaWitness.ModelIface.Decode.singletonAccess src i hi, hb, step,
          pure, EStateM.pure]

theorem modelLoop_run {w : Nat} (hw : 0 < w) (src init : BitVec w) (s : State) :
    (forIn (m := SailM) [0:Sail.Int.toNatChecked ((w : Int) - 1):1]i init (fun i v =>
      pure (.yield (Sail.BitVec.update v (Sail.Int.toNatChecked (((w : Int) - 1) - i))
        (ArmFull.Functions.Bit (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src
            (Sail.Int.toNatChecked i)]))))))) s =
      .ok src.reverse s := by
  have he : (Sail.Int.toNatChecked ((w : Int) - 1) : Int) = (w : Int) - 1 := by
    have h : 0 ≤ (w : Int) - 1 := by omega
    simp only [Sail.Int.toNatChecked, ite_eq_left h, Int.toNat_of_nonneg h]
  have range : ([0:Sail.Int.toNatChecked ((w : Int) - 1):1]i : IntRange) = RangeFold.bounds w := by
    unfold RangeFold.bounds
    congr
  rw [range]
  exact bitLoop_run src init s


end ReversalBit


def byteShape (wide : Bool) : Shape (dataSize wide) := .vector (.byte wide)

private noncomputable def reverseBits {esize : Nat} (element rev : BitVec esize) : SailM (BitVec
    esize) :=
  (( do
              let loop_i_lower : Nat := 0
              let loop_i_upper : Nat := (Sail.Int.toNatChecked ((esize -i 1)))
              (do
                let mut loop_vars_1 := rev
                for i in [loop_i_lower:loop_i_upper:1]i do
                  let rev := loop_vars_1
                  loop_vars_1 :=
                    (BitVec.update rev (Sail.Int.toNatChecked (((esize -i 1) -i i)))
                      (Bit
                        (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access element
                            (Sail.Int.toNatChecked (i)))]))))
                (pure loop_vars_1)) ) : SailM (BitVec esize) )

private theorem reverseBits_run (element rev : BitVec 8) (s : State) :
    reverseBits element rev s = .ok element.reverse s := by
  let body (i : Int) (v : BitVec 8) : SailM (ForInStep (BitVec 8)) :=
    pure (.yield (Sail.BitVec.update v (Sail.Int.toNatChecked (((8 : Int) - 1) - i))
      (ArmFull.Functions.Bit (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access element
        (Sail.Int.toNatChecked i)])))))
  have h : (forIn (m := SailM) [0:Sail.Int.toNatChecked ((8 : Int) - 1):1]i rev body) s =
      .ok element.reverse s :=
    ReversalBit.modelLoop_run (by decide) element rev s
  change EStateM.bind (forIn (m := SailM) [0:Sail.Int.toNatChecked ((8 : Int) - 1):1]i rev body)
    (fun v => pure v) s = _
  simp only [EStateM.bind, h, pure, EStateM.pure]

def rbitLane {w : Nat} (operand : BitVec w) (i : Nat) : BitVec 8 :=
  (element operand i 8).reverse

private def rbitStep {w : Nat} (operand : BitVec w) (acc : BitVec 8 × BitVec w × BitVec 8)
    (i : Nat) : BitVec 8 × BitVec w × BitVec 8 :=
  (element operand i 8, insert acc.2.1 i 8 (rbitLane operand i), rbitLane operand i)

private noncomputable def rbitBody {w : Nat} (operand : BitVec w)
    (i : Int) (acc : BitVec 8 × BitVec w × BitVec 8) :
    SailM (ForInStep (BitVec 8 × BitVec w × BitVec 8)) := do
  let (_, result, rev) := acc
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i 8)) ) : SailM (BitVec 8) )
  let element := (w__0 : (BitVec 8))
  let rev ← reverseBits element rev
  let w__1 ← (( do (Elem_set result i 8 (Sail.BitVec.castWidth rev)) ) : SailM (BitVec w) )
  let result := (w__1 : (BitVec w))
  let out ← pure ((element, result, rev))
  pure (.yield out)

private theorem rbitBody_run (wide : Bool) (operand : BitVec (dataSize wide))
    (i : Nat) (hi : i < (byteShape wide).lanes)
    (acc : BitVec 8 × BitVec (dataSize wide) × BitVec 8) (s : State) :
    rbitBody operand i acc s = .ok (.yield (rbitStep operand acc i)) s := by
  have inside : (i + 1) * 8 ≤ dataSize wide := (byteShape wide).inBounds i hi
  simp only [rbitBody, rbitLane, rbitStep, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand i 8 inside, Sail.BitVec.castWidth_eq, reverseBits_run,
    insert_run acc.2.1 i 8 _ inside, pure, EStateM.pure]

private noncomputable def rbitLoop {datasize esize : Nat} (elements : Nat)
    (operand : BitVec datasize) (element : BitVec esize) (result : BitVec datasize) (rev : BitVec
        esize) :
    SailM (BitVec esize × BitVec datasize × BitVec esize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
      (do
        let mut loop_vars := (element, result, rev)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element, result, rev) := loop_vars
          loop_vars ← do
            let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let element := (w__0 : (BitVec esize))
            let rev ← (( do
              let loop_i_lower : Nat := 0
              let loop_i_upper : Nat := (Sail.Int.toNatChecked ((esize -i 1)))
              (do
                let mut loop_vars_1 := rev
                for i in [loop_i_lower:loop_i_upper:1]i do
                  let rev := loop_vars_1
                  loop_vars_1 :=
                    (BitVec.update rev (Sail.Int.toNatChecked (((esize -i 1) -i i)))
                      (Bit
                        (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access element
                            (Sail.Int.toNatChecked (i)))]))))
                (pure loop_vars_1)) ) : SailM (BitVec esize) )
            let w__1 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth rev)) ) : SailM
              (BitVec datasize) )
            let result := (w__1 : (BitVec datasize))
            (pure ((element, result, rev)))
        (pure loop_vars)) ) : SailM ((BitVec esize) × (BitVec datasize) × (BitVec esize)) )

private theorem rbitLoop_run (wide : Bool) (operand seed : BitVec (dataSize wide))
    (initialA initialB : BitVec 8) (s : State) :
    (do
      let out ← rbitLoop (byteShape wide).lanes operand initialA seed initialB
      pure out.2.1 : SailM (BitVec (dataSize wide))) s =
      .ok ((byteShape wide).packed (rbitLane operand)) s := by
  let g := byteShape wide
  have hp : 0 < g.lanes := by cases wide <;> decide
  have stop : ((Sail.Int.toNatChecked ((g.lanes : Int) - 1) : Nat) : Int) = (g.lanes : Int) - 1 :=
      by
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
    omega
  change EStateM.bind (rbitLoop g.lanes operand initialA seed initialB) (fun v => pure v.2.1) s = _
  unfold rbitLoop
  simp only [stop]
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (initialA, seed, initialB) (rbitBody operand))
    (fun v => pure v)) (fun v => pure v.2.1) s = _
  have ran : (forIn (m := SailM) (RangeFold.bounds g.lanes)
      (initialA, seed, initialB) (rbitBody operand)) s =
    .ok ((List.range' 0 g.lanes).foldl (rbitStep operand) (initialA, seed, initialB)) s :=
    v10RangeFoldRunN g.lanes (rbitBody operand) (fun i acc => rbitStep operand acc i)
      (rbitBody_run wide operand) (initialA, seed, initialB) s
  simp only [EStateM.bind, ran, pure, EStateM.pure]
  have h := fold_project (List.range' 0 g.lanes) (fun v => v.2.1) (rbitStep operand)
    (fun acc i => insert acc i 8 (rbitLane operand i)) (fun _ _ => rfl) (initialA, seed, initialB)
  exact congrArg (fun v => EStateM.Result.ok v s) (h.trans (shape_fold_packed g _ seed))

def rbitValue (wide : Bool) (n : Fin 32) (r : Regs) : BitVec (dataSize wide) :=
  (byteShape wide).packed (rbitLane (readV n (dataSize wide) r))


noncomputable def rbitModel (wide : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_rbit d.val (dataSize wide) (byteShape wide).lanes
      8 n.val

private noncomputable def rbitWrite (wide : Bool) (d : Fin 32) (operand seed : BitVec (dataSize
    wide))
    (initialA initialB : BitVec 8) : SailM Unit := do
  let out ← rbitLoop (byteShape wide).lanes operand initialA seed initialB
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth out.2.1)

private theorem rbitWrite_run (wide : Bool) (d : Fin 32) (operand seed : BitVec (dataSize wide))
    (initialA initialB : BitVec 8) (s : State) :
    rbitWrite wide d operand seed initialA initialB s =
      V_set d.val (dataSize wide) ((byteShape wide).packed (rbitLane operand)) s := by
  have h := rbitLoop_run wide operand seed initialA initialB s
  cases ran : rbitLoop (byteShape wide).lanes operand initialA seed initialB s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨value, same⟩ := h
    subst t
    simp only [rbitWrite, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, value]

private noncomputable def rbitPhases (wide : Bool) (d n : Fin 32) : SailM Unit := do
  let w := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let seed ← (( do
    (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel 4683)
      (Sail.Int.toNatChecked (w : Int))) ) : SailM (BitVec w) )
  let a ← (( do (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel 4684)
    (Sail.Int.toNatChecked (8 : Int))) ) : SailM (BitVec 8) )
  let b ← (( do (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel 4685)
    (Sail.Int.toNatChecked (8 : Int))) ) : SailM (BitVec 8) )
  rbitWrite wide d operand seed a b

private theorem rbitPhases_eq (wide : Bool) (d n : Fin 32) :
    rbitModel wide d n = rbitPhases wide d n := by
  rfl

theorem rbitModel_run (wide : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (rbitModel wide d n) [4683, 4684, 4685] d (rbitValue wide n) := by
  intro s
  rw [rbitPhases_eq]
  have read (i : Fin 32) (t : State) := readV_run i (dataSize wide) (dataSize_legal wide) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [rbitPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [rbitPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, rbitWrite_run, rbitValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl



def add8x8 (x : BitVec 8) : BitVec 8 := x

def add8x16 (x : BitVec 16) : BitVec 8 :=
  add8x8 (x.extractLsb' 0 8) + add8x8 (x.extractLsb' 8 8)

def add8x32 (x : BitVec 32) : BitVec 8 :=
  add8x16 (x.extractLsb' 0 16) + add8x16 (x.extractLsb' 16 16)

def add8x64 (x : BitVec 64) : BitVec 8 :=
  add8x32 (x.extractLsb' 0 32) + add8x32 (x.extractLsb' 32 32)

def add8x128 (x : BitVec 128) : BitVec 8 :=
  add8x64 (x.extractLsb' 0 64) + add8x64 (x.extractLsb' 64 64)

def add16x16 (x : BitVec 16) : BitVec 16 := x

def add16x32 (x : BitVec 32) : BitVec 16 :=
  add16x16 (x.extractLsb' 0 16) + add16x16 (x.extractLsb' 16 16)

def add16x64 (x : BitVec 64) : BitVec 16 :=
  add16x32 (x.extractLsb' 0 32) + add16x32 (x.extractLsb' 32 32)

def add16x128 (x : BitVec 128) : BitVec 16 :=
  add16x64 (x.extractLsb' 0 64) + add16x64 (x.extractLsb' 64 64)

def add32x32 (x : BitVec 32) : BitVec 32 := x

def add32x64 (x : BitVec 64) : BitVec 32 :=
  add32x32 (x.extractLsb' 0 32) + add32x32 (x.extractLsb' 32 32)

def add32x128 (x : BitVec 128) : BitVec 32 :=
  add32x64 (x.extractLsb' 0 64) + add32x64 (x.extractLsb' 64 64)

def add64x64 (x : BitVec 64) : BitVec 64 := x

def add64x128 (x : BitVec 128) : BitVec 64 :=
  add64x64 (x.extractLsb' 0 64) + add64x64 (x.extractLsb' 64 64)

def reduceSites {wide : Bool} (l : Layout wide) : List Nat :=
  List.replicate (2 * l.lanes - 1) 1744

def tree {wide : Bool} (l : Layout wide) (x : BitVec (dataSize wide)) : BitVec l.bits :=
  match l with
  | .byte false => add8x64 x
  | .byte true => add8x128 x
  | .half false => add16x64 x
  | .half true => add16x128 x
  | .word false => add32x64 x
  | .word true => add32x128 x
  | .doubleword => add64x128 x

noncomputable def reducePrefix : SailM Bool :=
  (( do
    if ((← do
         if ((← do
              (HaveAltFP ())) : Bool)
         then
           (do
             let w__1 ← (( do (UsingAArch32 ()) ) : SailM Bool )
             (pure (((! w__1) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__3 ← (( do readReg FPCR ) : SailM (BitVec 64) )
        (pure ((((_get_FPCR_Type_AH w__3) == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )

noncomputable def reduceInteger {wide : Bool} (l : Layout wide)
    (x : BitVec (dataSize wide)) : SailM (BitVec l.bits) := do
  let _ ← reducePrefix
  fun s => .ok (tree l x) (BtiStep.bumpsState (reduceSites l) s)

def reduceValue {wide : Bool} (l : Layout wide) (n : Fin 32) (r : Regs) : BitVec l.bits :=
  tree l (readV n (dataSize wide) r)

noncomputable def reduceModel {wide : Bool} (l : Layout wide) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := dataSize wide) <$> V_read n.val (dataSize wide)
  let result ← Sail.BitVec.castWidth (m := l.bits) <$> reduceInteger l operand
  V_set d.val l.bits result



private theorem add8x8_run (real : Type) [SailReal real] (x : BitVec 8) (alt : Bool) (s : State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 8 alt s =
      .ok (add8x8 x) (BtiStep.bumpsState [1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((8 : Nat) : Int) - 1) = 7 by rfl] <;>
    change EStateM.Result.ok (x.extractLsb' 0 8) _ = _ <;>
    rw [BitVec.extractLsb'_eq_self] <;> rfl

private theorem add8x16_run (real : Type) [SailReal real] (x : BitVec 16) (alt : Bool) (s : State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 8 alt s =
      .ok (add8x16 x) (BtiStep.bumpsState [1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((16 : Nat) : Int) - 1) = 15 by rfl,
    show Sail.Int.toNatChecked (((16 : Nat) : Int).ediv 2) = 8 by rfl,
    show Sail.Int.toNatChecked (((8 : Nat) : Int) - 1) = 7 by rfl, show Sail.Int.toNatChecked (8 :
        Int) = 8 by rfl, show Sail.Int.toNatChecked (16 : Int) = 16 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((16 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((16 : Nat) : Int).ediv 2))) 8 alt bump =
      .ok (add8x8 (x.extractLsb' 8 8)) (BtiStep.bumpsState [1744] bump) :=
    add8x8_run real (x.extractLsb' 8 8) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((16 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      8 alt t = .ok (add8x8 (x.extractLsb' 0 8)) (BtiStep.bumpsState [1744] t) :=
    add8x8_run real (x.extractLsb' 0 8) alt t
  simp only [high, low, bump, add8x16, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add8x32_run (real : Type) [SailReal real] (x : BitVec 32) (alt : Bool) (s : State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 8 alt s =
      .ok (add8x32 x) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((32 : Nat) : Int) - 1) = 31 by rfl,
    show Sail.Int.toNatChecked (((32 : Nat) : Int).ediv 2) = 16 by rfl,
    show Sail.Int.toNatChecked (((16 : Nat) : Int) - 1) = 15 by rfl, show Sail.Int.toNatChecked (8
        : Int) = 8 by rfl, show Sail.Int.toNatChecked (32 : Int) = 32 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((32 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((32 : Nat) : Int).ediv 2))) 8 alt bump =
      .ok (add8x16 (x.extractLsb' 16 16)) (BtiStep.bumpsState [1744, 1744, 1744] bump) :=
    add8x16_run real (x.extractLsb' 16 16) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((32 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      8 alt t = .ok (add8x16 (x.extractLsb' 0 16)) (BtiStep.bumpsState [1744, 1744, 1744] t) :=
    add8x16_run real (x.extractLsb' 0 16) alt t
  simp only [high, low, bump, add8x32, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add8x64_run (real : Type) [SailReal real] (x : BitVec 64) (alt : Bool) (s : State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 8 alt s =
      .ok (add8x64 x) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744,
          1744, 1744, 1744, 1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2) = 32 by rfl,
    show Sail.Int.toNatChecked (((32 : Nat) : Int) - 1) = 31 by rfl, show Sail.Int.toNatChecked (8
        : Int) = 8 by rfl, show Sail.Int.toNatChecked (64 : Int) = 64 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((64 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2))) 8 alt bump =
      .ok (add8x32 (x.extractLsb' 32 32)) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744,
          1744] bump) :=
    add8x32_run real (x.extractLsb' 32 32) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      8 alt t = .ok (add8x32 (x.extractLsb' 0 32)) (BtiStep.bumpsState [1744, 1744, 1744, 1744,
          1744, 1744, 1744] t) :=
    add8x32_run real (x.extractLsb' 0 32) alt t
  simp only [high, low, bump, add8x64, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add8x128_run (real : Type) [SailReal real] (x : BitVec 128) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 8 alt s =
      .ok (add8x128 x) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744,
          1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744,
          1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((128 : Nat) : Int) - 1) = 127 by rfl,
    show Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) = 64 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl, show Sail.Int.toNatChecked (8
        : Int) = 8 by rfl, show Sail.Int.toNatChecked (128 : Int) = 128 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((128 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2))) 8 alt bump =
      .ok (add8x64 (x.extractLsb' 64 64)) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744,
          1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744] bump) :=
    add8x64_run real (x.extractLsb' 64 64) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      8 alt t = .ok (add8x64 (x.extractLsb' 0 64)) (BtiStep.bumpsState [1744, 1744, 1744, 1744,
          1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744] t) :=
    add8x64_run real (x.extractLsb' 0 64) alt t
  simp only [high, low, bump, add8x128, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add16x16_run (real : Type) [SailReal real] (x : BitVec 16) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 16 alt s =
      .ok (add16x16 x) (BtiStep.bumpsState [1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((16 : Nat) : Int) - 1) = 15 by rfl] <;>
    change EStateM.Result.ok (x.extractLsb' 0 16) _ = _ <;>
    rw [BitVec.extractLsb'_eq_self] <;> rfl

private theorem add16x32_run (real : Type) [SailReal real] (x : BitVec 32) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 16 alt s =
      .ok (add16x32 x) (BtiStep.bumpsState [1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((32 : Nat) : Int) - 1) = 31 by rfl,
    show Sail.Int.toNatChecked (((32 : Nat) : Int).ediv 2) = 16 by rfl,
    show Sail.Int.toNatChecked (((16 : Nat) : Int) - 1) = 15 by rfl, show Sail.Int.toNatChecked
        (16 : Int) = 16 by rfl, show Sail.Int.toNatChecked (32 : Int) = 32 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((32 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((32 : Nat) : Int).ediv 2))) 16 alt bump =
      .ok (add16x16 (x.extractLsb' 16 16)) (BtiStep.bumpsState [1744] bump) :=
    add16x16_run real (x.extractLsb' 16 16) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((32 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      16 alt t = .ok (add16x16 (x.extractLsb' 0 16)) (BtiStep.bumpsState [1744] t) :=
    add16x16_run real (x.extractLsb' 0 16) alt t
  simp only [high, low, bump, add16x32, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add16x64_run (real : Type) [SailReal real] (x : BitVec 64) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 16 alt s =
      .ok (add16x64 x) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2) = 32 by rfl,
    show Sail.Int.toNatChecked (((32 : Nat) : Int) - 1) = 31 by rfl, show Sail.Int.toNatChecked
        (16 : Int) = 16 by rfl, show Sail.Int.toNatChecked (64 : Int) = 64 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((64 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2))) 16 alt bump =
      .ok (add16x32 (x.extractLsb' 32 32)) (BtiStep.bumpsState [1744, 1744, 1744] bump) :=
    add16x32_run real (x.extractLsb' 32 32) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      16 alt t = .ok (add16x32 (x.extractLsb' 0 32)) (BtiStep.bumpsState [1744, 1744, 1744] t) :=
    add16x32_run real (x.extractLsb' 0 32) alt t
  simp only [high, low, bump, add16x64, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add16x128_run (real : Type) [SailReal real] (x : BitVec 128) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 16 alt s =
      .ok (add16x128 x) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744, 1744,
          1744, 1744, 1744, 1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((128 : Nat) : Int) - 1) = 127 by rfl,
    show Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) = 64 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl, show Sail.Int.toNatChecked
        (16 : Int) = 16 by rfl, show Sail.Int.toNatChecked (128 : Int) = 128 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((128 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2))) 16 alt bump =
      .ok (add16x64 (x.extractLsb' 64 64)) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744,
          1744, 1744] bump) :=
    add16x64_run real (x.extractLsb' 64 64) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      16 alt t = .ok (add16x64 (x.extractLsb' 0 64)) (BtiStep.bumpsState [1744, 1744, 1744, 1744,
          1744, 1744, 1744] t) :=
    add16x64_run real (x.extractLsb' 0 64) alt t
  simp only [high, low, bump, add16x128, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add32x32_run (real : Type) [SailReal real] (x : BitVec 32) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 32 alt s =
      .ok (add32x32 x) (BtiStep.bumpsState [1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((32 : Nat) : Int) - 1) = 31 by rfl] <;>
    change EStateM.Result.ok (x.extractLsb' 0 32) _ = _ <;>
    rw [BitVec.extractLsb'_eq_self] <;> rfl

private theorem add32x64_run (real : Type) [SailReal real] (x : BitVec 64) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 32 alt s =
      .ok (add32x64 x) (BtiStep.bumpsState [1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2) = 32 by rfl,
    show Sail.Int.toNatChecked (((32 : Nat) : Int) - 1) = 31 by rfl, show Sail.Int.toNatChecked
        (32 : Int) = 32 by rfl, show Sail.Int.toNatChecked (64 : Int) = 64 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((64 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2))) 32 alt bump =
      .ok (add32x32 (x.extractLsb' 32 32)) (BtiStep.bumpsState [1744] bump) :=
    add32x32_run real (x.extractLsb' 32 32) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((64 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      32 alt t = .ok (add32x32 (x.extractLsb' 0 32)) (BtiStep.bumpsState [1744] t) :=
    add32x32_run real (x.extractLsb' 0 32) alt t
  simp only [high, low, bump, add32x64, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add32x128_run (real : Type) [SailReal real] (x : BitVec 128) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 32 alt s =
      .ok (add32x128 x) (BtiStep.bumpsState [1744, 1744, 1744, 1744, 1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((128 : Nat) : Int) - 1) = 127 by rfl,
    show Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) = 64 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl, show Sail.Int.toNatChecked
        (32 : Int) = 32 by rfl, show Sail.Int.toNatChecked (128 : Int) = 128 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((128 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2))) 32 alt bump =
      .ok (add32x64 (x.extractLsb' 64 64)) (BtiStep.bumpsState [1744, 1744, 1744] bump) :=
    add32x64_run real (x.extractLsb' 64 64) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      32 alt t = .ok (add32x64 (x.extractLsb' 0 64)) (BtiStep.bumpsState [1744, 1744, 1744] t) :=
    add32x64_run real (x.extractLsb' 0 64) alt t
  simp only [high, low, bump, add32x128, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem add64x64_run (real : Type) [SailReal real] (x : BitVec 64) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 64 alt s =
      .ok (add64x64 x) (BtiStep.bumpsState [1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl] <;>
    change EStateM.Result.ok (x.extractLsb' 0 64) _ = _ <;>
    rw [BitVec.extractLsb'_eq_self] <;> rfl

private theorem add64x128_run (real : Type) [SailReal real] (x : BitVec 128) (alt : Bool) (s :
    State) :
    Reduce__1 (real := real) .ReduceOp_ADD x 64 alt s =
      .ok (add64x128 x) (BtiStep.bumpsState [1744, 1744, 1744] s) := by
  rw [Reduce__1.eq_def]
  simp (config := {decide := true}) only [ArmFull.assert, PreSail.assert, Sail.BitVec.length,
    bind, EStateM.bind, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, ↓reduceIte, BitVec.castWidth_eq,
    Bool.or_true, Bool.true_or,
    show Sail.Int.toNatChecked (((128 : Nat) : Int) - 1) = 127 by rfl,
    show Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) = 64 by rfl,
    show Sail.Int.toNatChecked (((64 : Nat) : Int) - 1) = 63 by rfl, show Sail.Int.toNatChecked
        (64 : Int) = 64 by rfl, show Sail.Int.toNatChecked (128 : Int) = 128 by rfl, dite_eq_left]
  let bump := bumpState 1744 s
  have high : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x (Sail.Int.toNatChecked (((128 : Nat) : Int) - 1))
        (Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2))) 64 alt bump =
      .ok (add64x64 (x.extractLsb' 64 64)) (BtiStep.bumpsState [1744] bump) :=
    add64x64_run real (x.extractLsb' 64 64) alt bump
  have low (t : State) : Reduce__1 (real := real) .ReduceOp_ADD
      (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (((Sail.Int.toNatChecked (((128 : Nat) : Int).ediv 2) : Nat) : Int)
            - 1)) 0)
      64 alt t = .ok (add64x64 (x.extractLsb' 0 64)) (BtiStep.bumpsState [1744] t) :=
    add64x64_run real (x.extractLsb' 0 64) alt t
  simp only [high, low, bump, add64x128, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem tree_run (real : Type) [SailReal real] {wide : Bool} (l : Layout wide)
    (x : BitVec (dataSize wide)) (alt : Bool) (s : State) :
    Reduce__1 (real := real) .ReduceOp_ADD x l.bits alt s =
      .ok (tree l x) (BtiStep.bumpsState (reduceSites l) s) := by
  cases l
  case doubleword => exact add64x128_run real x alt s
  all_goals cases wide
  · exact add8x64_run real x alt s
  · exact add8x128_run real x alt s
  · exact add16x64_run real x alt s
  · exact add16x128_run real x alt s
  · exact add32x64_run real x alt s
  · exact add32x128_run real x alt s

private theorem reducePrefix_preserves (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ alt, reducePrefix s = .ok alt s := by
  cases hf : featureAt s.regs .FEAT_AFP with
  | false =>
    exact ⟨false, by
      simp [reducePrefix, HaveAltFP, hEodM.feature_run, hf, bind, EStateM.bind, pure, EStateM.pure]⟩
  | true =>
    refine ⟨_get_FPCR_Type_AH s.regs.FPCR == 1#1, ?_⟩
    simp [reducePrefix, HaveAltFP, hEodM.feature_run, hf, hEodM.usingAArch32_run s cfg.aarch64
        cfg.aa64el0,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]

private theorem reduce_eq (real : Type) [SailReal real] {wide : Bool} (l : Layout wide)
    (x : BitVec (dataSize wide)) :
    Reduce (real := real) .ReduceOp_ADD x l.bits = reduceInteger l x := by
  funext s
  change EStateM.bind reducePrefix
    (fun alt => Sail.BitVec.castWidth (m := l.bits) <$> Reduce__1 (real := real) .ReduceOp_ADD x
        l.bits alt) s = _
  cases h : reducePrefix s <;>
    simp only [reduceInteger, bind, EStateM.bind, h, Functor.map, EStateM.map, tree_run,
        Sail.BitVec.castWidth_eq]

theorem reduceWidth {wide : Bool} (l : Layout wide) : SimdReg.Width l.bits := by
  cases l <;> simp [SimdReg.Width, Layout.bits]


theorem reduceModel_simd_eq (real : Type) [SailReal real] {wide : Bool} (l : Layout wide)
    (d n : Fin 32) :
    execute_aarch64_instrs_vector_reduce_add_simd (real := real) d.val (dataSize wide) l.bits n.val
      .ReduceOp_ADD = reduceModel l d n := by
  simp only [execute_aarch64_instrs_vector_reduce_add_simd, reduceModel, reduce_eq real l,
    Sail.BitVec.castWidth_eq, bind, Functor.map, EStateM.map]

theorem reduceModel_sisd_eq (real : Type) [SailReal real] (d n : Fin 32) :
    execute_aarch64_instrs_vector_reduce_add_sisd (real := real) d.val 128 64 n.val .ReduceOp_ADD =
      reduceModel .doubleword d n := by
  rw [← reduceModel_simd_eq real Layout.doubleword]
  have fit : ((128 : Nat) ≥b 64) = true := rfl
  funext s
  cases checked : CheckFPAdvSIMDEnabled64 () s with
  | error e t =>
    simp only [execute_aarch64_instrs_vector_reduce_add_sisd,
        execute_aarch64_instrs_vector_reduce_add_simd,
      bind, EStateM.bind, checked]
  | ok a t =>
    simp (config := {decide := true}) only [execute_aarch64_instrs_vector_reduce_add_sisd,
      execute_aarch64_instrs_vector_reduce_add_simd, dataSize, Layout.bits, bind, EStateM.bind,
      checked, Functor.map, EStateM.map,
      ArmFull.assert, PreSail.assert, fit, pure, EStateM.pure, if_pos (Eq.refl true), ↓reduceIte]
          <;> rfl

theorem reduceModel_run {wide : Bool} (l : Layout wide) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    reduceModel l d n s = (VectorResult.prog (reduceSites l) d (reduceValue l n)).run s := by
  rw [VectorResult.prog, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [reduceModel, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok v t =>
    cases v
    have same := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have ready : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    obtain ⟨alt, halt⟩ := reducePrefix_preserves t ready
    let out := BtiStep.bumpsState (reduceSites l) t
    have regs : out.regs = t.regs := bumpsState_regs _ _
    have outReady : ReadyBtiStep.ExecutionConfig out.regs := by rwa [regs]
    have store := hSVS.writeV_run d (reduceWidth l) (reduceValue l n) out outReady
    rw [regs] at store
    simp only [reduceModel, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, readV_run n (dataSize wide) (dataSize_legal wide), Sail.BitVec.castWidth_eq,
      reduceInteger, halt, run_bumps]
    exact store


private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def rbitProg (q : BitVec 1) (d n : Fin 32) : Prog :=
  VectorResult.prog [4683, 4684, 4685] d (rbitValue (q == 1#1) n)

def addpScalarLayout (size : BitVec 2) : Option (Layout true) :=
  if size == 3#2 then some .doubleword else none

def addpScalarProg (size : BitVec 2) (d n : Fin 32) : Prog :=
  match addpScalarLayout size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog (reduceSites l) d (reduceValue l n)

private noncomputable def addpScalarModelFor (size : BitVec 2) (d n : Fin 32) : SailM Unit :=
  match addpScalarLayout size with
  | none => sailThrow (.Error_Undefined ())
  | some l => reduceModel l d n

def addvProg (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match reduceLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog (reduceSites l) d (reduceValue l n)

private noncomputable def addvModelFor (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    SailM Unit :=
  match reduceLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => reduceModel l d n

theorem step_rbit {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit
      = Form.value
      Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (rbitProg q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (hVR.result_run (dataSize_legal (q == 1#1))
      (rbitModel_run (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
      (hRdy.preparedConfig ready _ []))
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨37, by change 37 < 42; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x2E605800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 718 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit
    (fld word 0 5) (fld word 5 5) (fld word 30 1) _ = _
  rw [hrd, hrn, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases widths q with rfl | rfl <;>
    simp only [decode_rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit,
      nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_addp_scalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd
      = Form.value
      Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd)
    (hsz : fld word 22 2 = size) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addpScalarProg size ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := addpScalarModelFor size ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti
      ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨13, by change 13 < 39; decide⟩
    have hp : word &&& 0xFF3FFC00#32 = 0x5E31B800#32 := pinned
    have hroute := decodeCertified (real := real) pc s 0 hseg none 32 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd
      (fld word 0 5) (fld word 5 5) (fld word 22 2) _ = _
    rw [hrd, hrn, hsz]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases sizes size with rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd,
        addpScalarModelFor, addpScalarLayout, Layout.bits, Layout.lanes,
        dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;>
      first | rfl | (simp only [← reduceModel_sisd_eq real] <;> rfl)
  · cases h : addpScalarLayout size with
    | none => simp only [addpScalarModelFor, addpScalarProg, h]; rfl
    | some l =>
      simp only [addpScalarModelFor, addpScalarProg, h]
      exact reduceModel_run l ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _
        (hRdy.preparedConfig ready _ [])

theorem step_addv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd
      = Form.value
      Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addvProg size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := addvModelFor size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨14, by change 14 < 39; decide⟩
    have hp : word &&& 0xBF3FFC00#32 = 0x0E31B800#32 := pinned
    have hroute := decodeCertified (real := real) pc s 0 hseg none 33 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd
      (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
    rw [hrd, hrn, hsz, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd,
        addvModelFor, reduceLayout, Layout.bits, Layout.lanes,
        dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;>
      first | rfl | (simp only [← reduceModel_simd_eq real] <;> rfl)
  · cases h : reduceLayout (q == 1#1) size with
    | none => simp only [addvModelFor, addvProg, h]; rfl
    | some l =>
      simp only [addvModelFor, addvProg, h]
      exact reduceModel_run l ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _
        (hRdy.preparedConfig ready _ [])

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithRbitAddp
