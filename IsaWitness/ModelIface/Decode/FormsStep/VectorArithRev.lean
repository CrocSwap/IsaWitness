/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` REV16/REV32/REV64 (3 forms, mechanically ported; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithRev

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal


inductive RevKind where
  | half | word | double

inductive RevLayout : RevKind → Bool → Type where
  | halfByte (wide : Bool) : RevLayout .half wide
  | wordByte (wide : Bool) : RevLayout .word wide
  | wordHalf (wide : Bool) : RevLayout .word wide
  | doubleByte (wide : Bool) : RevLayout .double wide
  | doubleHalf (wide : Bool) : RevLayout .double wide
  | doubleWord (wide : Bool) : RevLayout .double wide

namespace RevLayout

def bits {kind : RevKind} {wide : Bool} : RevLayout kind wide → Nat
  | .halfByte _ | .wordByte _ | .doubleByte _ => 8
  | .wordHalf _ | .doubleHalf _ => 16
  | .doubleWord _ => 32

def group {kind : RevKind} {wide : Bool} : RevLayout kind wide → Nat
  | .halfByte _ | .wordHalf _ | .doubleWord _ => 2
  | .wordByte _ | .doubleHalf _ => 4
  | .doubleByte _ => 8

def containers {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : Nat :=
  dataSize wide / (g.group * g.bits)

def lanes {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : Nat :=
  g.containers * g.group

def fromEncoding (kind : RevKind) (wide : Bool) (size : BitVec 2) : Option (RevLayout kind wide) :=
  match kind with
  | .half =>
    match size.toNat with
    | 0 => some (.halfByte wide)
    | _ => none
  | .word =>
    match size.toNat with
    | 0 => some (.wordByte wide)
    | 1 => some (.wordHalf wide)
    | _ => none
  | .double =>
    match size.toNat with
    | 0 => some (.doubleByte wide)
    | 1 => some (.doubleHalf wide)
    | 2 => some (.doubleWord wide)
    | _ => none

def source {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (p : Nat × Nat) : Nat :=
  p.1 * g.group + p.2

def destination {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (p : Nat × Nat) : Nat :=
  p.1 * g.group + (g.group - 1 - p.2)

def schedule {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : List (Nat × Nat) :=
  (List.range' 0 g.containers).flatMap fun c => (List.range' 0 g.group).map fun k => (c, k)

def put {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (operand result : BitVec
    (dataSize wide))
    (p : Nat × Nat) : BitVec (dataSize wide) :=
  insert result (g.destination p) g.bits (element operand (g.source p) g.bits)

def compute {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (operand : BitVec (dataSize
    wide)) :
    BitVec (dataSize wide) :=
  g.schedule.foldl (g.put operand) 0

end RevLayout


-- CORE: each REV container divides the vector into complete groups of legal elements.

namespace RevLayout

theorem bitsPos {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : 0 < g.bits := by
  cases g <;> simp [bits]

theorem groupPos {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) : 0 < g.group := by
  cases g <;> simp [group]

theorem covers {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) :
    g.lanes * g.bits = dataSize wide := by
  cases g <;> cases wide <;> decide

theorem insideGroup {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (container lane : Nat)
    (hc : container < g.containers) (hl : lane < g.group) :
    (container * g.group + lane + 1) * g.bits ≤ dataSize wide := by
  have ends : (container + 1) * g.group ≤ g.containers * g.group :=
    Nat.mul_le_mul_right _ hc
  have plus : (container + 1) * g.group = container * g.group + g.group :=
    Nat.succ_mul container g.group
  calc
    (container * g.group + lane + 1) * g.bits ≤ g.lanes * g.bits :=
      Nat.mul_le_mul_right _ (by unfold lanes; omega)
    _ = dataSize wide := g.covers

theorem scheduleCovers {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (j : Nat)
    (hj : j < g.lanes) : ∃ p ∈ g.schedule, g.destination p = j := by
  let c := j / g.group
  let r := j % g.group
  let k := g.group - 1 - r
  have hc : c < g.containers := (Nat.div_lt_iff_lt_mul g.groupPos).mpr hj
  have hr : r < g.group := Nat.mod_lt _ g.groupPos
  have hk : k < g.group := by
    have := g.groupPos
    omega
  have ends : c * g.group + r = j := by
    simpa [c, r, Nat.mul_comm] using Nat.div_add_mod j g.group
  refine ⟨(c, k), ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨c, List.mem_range'.mpr ⟨c, hc, by simp⟩, ?_⟩
    exact List.mem_map.mpr ⟨k, List.mem_range'.mpr ⟨k, hk, by simp⟩, rfl⟩
  · change c * g.group + (g.group - 1 - k) = j
    omega

theorem compute_overwrites {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand seed : BitVec (dataSize wide)) :
    g.schedule.foldl (g.put operand) seed = g.compute operand := by
  have normalized : g.put operand = fun result p =>
      Sail.BitVec.updateSubrange' result (g.destination p * g.bits) g.bits
        (element operand (g.source p) g.bits) := by
    funext result p
    exact insert_aligned _ _ _ g.bitsPos _
  simp only [compute, normalized]
  exact fold_seed_cover g.schedule g.destination (fun p => element operand (g.source p) g.bits)
    g.bitsPos g.covers g.scheduleCovers seed 0

end RevLayout


def revValue {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (n : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  g.compute (readV n (dataSize wide) r)

noncomputable def revModel {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (d n : Fin 32)
    : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_rev g.containers d.val (dataSize wide) g.group
      g.bits n.val



private abbrev RevAccumulator (w : Nat) := Int × BitVec w × Int

private noncomputable def laneBody {w : Nat} (esize : Nat) (operand : BitVec w)
    (_ : Int) (acc : RevAccumulator w) : SailM (ForInStep (RevAccumulator w)) := do
  let (element, result, rev_element) := acc
  let rev_element : Int := rev_element
  let element : Int := element
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand element esize))
    ) : SailM (BitVec esize) )
  let w__1 ← (( do (Elem_set result rev_element esize (Sail.BitVec.castWidth w__0)) ) : SailM
      (BitVec w) )
  let result := (w__1 : (BitVec w))
  let element : Int := (element +i 1)
  let rev_element : Int := (rev_element -i 1)
  let next ← pure ((element, result, rev_element))
  pure (.yield next)

private def innerEmbed {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (container i : Nat)
    (result : BitVec (dataSize wide)) : RevAccumulator (dataSize wide) :=
  (g.source (container, i), result, ((container * g.group : Nat) : Int) + g.group - 1 - i)

private theorem laneBody_run {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand : BitVec (dataSize wide)) (container : Nat) (hc : container < g.containers)
    (i : Nat) (hi : i < g.group) (result : BitVec (dataSize wide)) (s : State) :
    laneBody g.bits operand i (innerEmbed g container i result) s =
      .ok (.yield (innerEmbed g container (i + 1) (g.put operand result (container, i)))) s := by
  have sourceFit := g.insideGroup container i hc hi
  have revFit : g.group - 1 - i < g.group := by omega
  have destFit := g.insideGroup container (g.group - 1 - i) hc revFit
  have read : Elem_read operand (g.source (container, i) : Int) g.bits s =
      .ok (element operand (g.source (container, i)) g.bits) s :=
    element_run operand _ _ sourceFit s
  have write : Elem_set result (g.destination (container, i) : Int) g.bits
      (element operand (g.source (container, i)) g.bits) s =
      .ok (g.put operand result (container, i)) s :=
    insert_run result _ _ _ destFit s
  have destination :
      (((container * g.group : Nat) : Int) + g.group - 1 - i) =
      (g.destination (container, i) : Int) := by
    have withoutLast : 1 ≤ g.group := g.groupPos
    have earlier : i ≤ g.group - 1 := by omega
    simp only [RevLayout.destination, Int.natCast_add, Int.ofNat_sub earlier, Int.ofNat_sub
        withoutLast]
    omega
  have advance : (g.source (container, i) : Int) + 1 = (g.source (container, i + 1) : Int) := by
    simp [RevLayout.source, Int.add_assoc]
  have nextEnd : ((container * g.group : Nat) : Int) + g.group - 1 - (i : Int) - 1 =
      ((container * g.group : Nat) : Int) + g.group - 1 - ((i + 1 : Nat) : Int) := by
    push_cast
    omega
  simp only [laneBody, innerEmbed, bind, EStateM.bind, Functor.map, EStateM.map,
    read, Sail.BitVec.castWidth_eq, destination, write, pure, EStateM.pure, advance]
  rw [← destination, nextEnd]

private noncomputable def innerLoop {datasize : Nat} (elements_per_container : Int)
    (esize : Nat) (operand : BitVec datasize) (element : Int) (result : BitVec datasize)
    (rev_element : Int) : SailM (RevAccumulator datasize) := do
  let loop_e_lower : Nat := 0
  let loop_e_upper : Int := (elements_per_container -i 1)
  (do
    let mut loop_vars_1 := (element, result, rev_element)
    for e in [loop_e_lower:loop_e_upper:1]i do
      let (element, result, rev_element) := loop_vars_1
      loop_vars_1 ← do
        let rev_element : Int := rev_element
        let element : Int := element
        let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand element esize))
          ) : SailM (BitVec esize) )
        let w__1 ← (( do (Elem_set result rev_element esize (Sail.BitVec.castWidth w__0))
          ) : SailM (BitVec datasize) )
        let result := (w__1 : (BitVec datasize))
        let element : Int := (element +i 1)
        let rev_element : Int := (rev_element -i 1)
        (pure ((element, result, rev_element)))
    (pure loop_vars_1))

private def groupStep {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand result : BitVec (dataSize wide)) (container : Nat) : BitVec (dataSize wide) :=
  (List.range' 0 g.group).foldl (fun r k => g.put operand r (container, k)) result

private theorem innerLoop_run {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand result : BitVec (dataSize wide)) (container : Nat) (hc : container < g.containers)
    (s : State) :
    innerLoop g.group g.bits operand (innerEmbed g container 0 result).1
      (innerEmbed g container 0 result).2.1 (innerEmbed g container 0 result).2.2 s =
      .ok (innerEmbed g container g.group (groupStep g operand result container)) s := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.group) (innerEmbed g container 0
      result)
    (laneBody g.bits operand)) (fun v => pure v) s = _
  have h := hRF.runIndexed g.group (laneBody g.bits operand)
    (fun r k => g.put operand r (container, k)) (innerEmbed g container) result s
    (fun k hk r => laneBody_run g operand container hc k hk r s)
  simp only [EStateM.bind, h, pure, EStateM.pure, groupStep]

private def outerEmbed {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (prior : Int)
    (container : Nat) (result : BitVec (dataSize wide)) : RevAccumulator (dataSize wide) :=
  (container * g.group, result,
    if container = 0 then prior else ((container * g.group : Nat) : Int) - g.group - 1)

private noncomputable def containerBody {w : Nat} (esize : Nat) (group : Int) (operand : BitVec w)
    (_ : Int) (acc : RevAccumulator w) : SailM (ForInStep (RevAccumulator w)) := do
  let (element, result, _) := acc
  let rev_element : Int := ((element +i group) -i 1)
  let out ← innerLoop group esize operand element result rev_element
  pure (.yield out)

private theorem containerBody_run {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand : BitVec (dataSize wide)) (initial : Int) (container : Nat)
    (hc : container < g.containers) (result : BitVec (dataSize wide)) (s : State) :
    containerBody g.bits g.group operand container (outerEmbed g initial container result) s =
      .ok (.yield (outerEmbed g initial (container + 1) (groupStep g operand result container))) s
          := by
  have input : innerLoop (g.group : Int) g.bits operand (outerEmbed g initial container result).1
      result
      (((outerEmbed g initial container result).1 + (g.group : Int)) - 1) s =
      .ok (innerEmbed g container g.group (groupStep g operand result container)) s := by
    simpa [innerEmbed, outerEmbed, RevLayout.source] using innerLoop_run g operand result
        container hc s
  change EStateM.bind
    (innerLoop (g.group : Int) g.bits operand (outerEmbed g initial container result).1 result
      (((outerEmbed g initial container result).1 + (g.group : Int)) - 1))
    (fun out => pure (ForInStep.yield out)) s = _
  simp only [EStateM.bind, input, pure, EStateM.pure]
  have advance : (container + 1) * g.group = container * g.group + g.group := Nat.succ_mul _ _
  have skip : container + 1 ≠ 0 := by omega
  have last : ((container * g.group : Nat) : Int) + g.group - 1 - g.group =
      ((container * g.group : Nat) : Int) + g.group - g.group - 1 := by omega
  simp only [innerEmbed, outerEmbed, RevLayout.source, advance, Int.natCast_add, last, skip,
      ↓reduceIte,
    Int.add_mul, Int.one_mul, ← Int.natCast_mul, Nat.one_mul]

private noncomputable def outerLoop {datasize : Nat} (containers elements_per_container : Int)
    (esize : Nat) (operand result : BitVec datasize) (element rev_element : Int) :
    SailM (RevAccumulator datasize) :=
  (( do
      let loop_c_lower : Nat := 0
      let loop_c_upper : Int := (containers -i 1)
      (do
        let mut loop_vars := (element, result, rev_element)
        for c in [loop_c_lower:loop_c_upper:1]i do
          let (element, result, rev_element) := loop_vars
          loop_vars ← do
            let rev_element : Int := ((element +i elements_per_container) -i 1)
            let loop_e_lower : Nat := 0
            let loop_e_upper : Int := (elements_per_container -i 1)
            (do
              let mut loop_vars_1 := (element, result, rev_element)
              for e in [loop_e_lower:loop_e_upper:1]i do
                let (element, result, rev_element) := loop_vars_1
                loop_vars_1 ← do
                  let rev_element : Int := rev_element
                  let element : Int := element
                  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand element esize))
                    ) : SailM (BitVec esize) )
                  let w__1 ← (( do (Elem_set result rev_element esize (Sail.BitVec.castWidth w__0))
                    ) : SailM (BitVec datasize) )
                  let result := (w__1 : (BitVec datasize))
                  let element : Int := (element +i 1)
                  let rev_element : Int := (rev_element -i 1)
                  (pure ((element, result, rev_element)))
              (pure loop_vars_1))
        (pure loop_vars)) ) : SailM (Int × (BitVec datasize) × Int) )

private theorem outerLoop_run {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (operand seed : BitVec (dataSize wide)) (prior : Int) (s : State) :
    (do let out ← outerLoop g.containers g.group g.bits operand seed 0 prior
        pure out.2.1 : SailM (BitVec (dataSize wide))) s = .ok (g.compute operand) s := by
  have start : outerEmbed g prior 0 seed = (0, seed, prior) := by simp [outerEmbed]
  unfold outerLoop
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.containers) (0, seed, prior)
      (containerBody g.bits g.group operand)) (fun v => pure v)) (fun v => pure v.2.1) s = _
  rw [← start]
  have h := hRF.runIndexed g.containers (containerBody g.bits g.group operand)
    (groupStep g operand) (outerEmbed g prior) seed s
    (fun c hc r => containerBody_run g operand prior c hc r s)
  simp only [EStateM.bind, h, pure, EStateM.pure]
  change EStateM.Result.ok ((List.range' 0 g.containers).foldl (groupStep g operand) seed) s = _
  have shape : g.schedule.foldl (g.put operand) seed =
      (List.range' 0 g.containers).foldl (groupStep g operand) seed := by
    simp only [RevLayout.schedule, List.foldl_flatMap, List.foldl_map, groupStep]
    rfl
  exact congrArg (fun v => EStateM.Result.ok v s) (shape.symm.trans (g.compute_overwrites operand
      seed))


private noncomputable def revWrite {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (d :
    Fin 32)
    (operand seed : BitVec (dataSize wide)) (prior : Int) : SailM Unit := do
  let out ← outerLoop g.containers g.group g.bits operand seed 0 prior
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth out.2.1)

private theorem revWrite_run {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (d : Fin 32)
    (operand seed : BitVec (dataSize wide)) (prior : Int) (s : State) :
    revWrite g d operand seed prior s = V_set d.val (dataSize wide) (g.compute operand) s := by
  have h := outerLoop_run g operand seed prior s
  cases ran : outerLoop g.containers g.group g.bits operand seed 0 prior s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨value, same⟩ := h
    subst t
    simp only [revWrite, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, value]

private noncomputable def revPhases {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
    (d n : Fin 32) : SailM Unit := do
  let datasize := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := datasize) <$> V_read n.val datasize
  let seed ← (( do
    (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel 4737)
      (Sail.Int.toNatChecked (datasize : Int))) ) : SailM (BitVec datasize) )
  let prior ← (( do (undefined_int_at (← PreSail.occLabel 4738) ()) ) : SailM Int )
  revWrite g d operand seed prior

private theorem revPhases_eq {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (d n : Fin
    32) :
    revModel g d n = revPhases g d n := by
  rfl

theorem revModel_run {kind : RevKind} {wide : Bool} (g : RevLayout kind wide) (d n : Fin 32) :
    VectorResult.ResultEquation (revModel g d n) [4737, 4738] d (revValue g n) := by
  intro s
  rw [revPhases_eq]
  have read (i : Fin 32) (t : State) := readV_run i (dataSize wide) (dataSize_legal wide) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [revPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [revPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.undefined_int_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, revWrite_run, revValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl



def revResult (kind : RevKind) (size : BitVec 2) (q : BitVec 1) (n : Fin 32) (r : Regs) :
    BitVec (dataSize (q == 1#1)) :=
  match RevLayout.fromEncoding kind (q == 1#1) size with
  | none => 0
  | some g => revValue g n r

def revProg (kind : RevKind) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if (RevLayout.fromEncoding kind (q == 1#1) size).isSome then
    VectorResult.prog [4737, 4738] d (revResult kind size q n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def revModelFor (kind : RevKind) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match RevLayout.fromEncoding kind (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => revModel g d n

private theorem revModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (kind : RevKind) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    revModelFor kind size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (revProg kind size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : RevLayout.fromEncoding kind (q == 1#1) size with
  | none => simp only [revModelFor, revProg, h, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]; rfl
  | some g =>
    simp only [revModelFor, revProg, h, Option.isSome_some, ↓reduceIte]
    have hval : revResult kind size q n = revValue g n := by funext r; simp only [revResult, h]
    rw [hval]
    exact hVR.result_run (dataSize_legal _) (revModel_run g d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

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
theorem step_rev16 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev
      = Form.value
      Form.rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (revProg .half size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (revModelFor_run ready .half size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨38, by change 38 < 42; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E201800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 739 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev,
      revModelFor, RevLayout.fromEncoding, revModel, RevLayout.containers,
      RevLayout.group, RevLayout.bits, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_rev32 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev
      = Form.value
      Form.rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (revProg .word size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (revModelFor_run ready .word size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨39, by change 39 < 42; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E200800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 740 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev,
      revModelFor, RevLayout.fromEncoding, revModel, RevLayout.containers,
      RevLayout.group, RevLayout.bits, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_rev64 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev
      = Form.value
      Form.rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (revProg .double size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (revModelFor_run ready .double size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨40, by change 40 < 42; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E200800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 741 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev,
      revModelFor, RevLayout.fromEncoding, revModel, RevLayout.containers,
      RevLayout.group, RevLayout.bits, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithRev
