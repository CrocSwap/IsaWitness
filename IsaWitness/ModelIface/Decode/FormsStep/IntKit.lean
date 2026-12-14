/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Groups.DataProcImm.Whole
public import IsaWitness.ModelIface.Decode.Groups.DataProcReg.Whole
public import IsaWitness.ModelIface.Decode.Groups.BranchExcSys.Whole
public import IsaWitness.ModelIface.Decode.FixedBits
public import IsaWitness.ModelIface.Decode.BitMasks
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep

/-!
# `FormsStep.IntKit`: shared decode-top routing & execution helpers for `Forms.Open.step`

Provides certified top-level dispatch from `__DecodeA64` into `DataProcImm` (and later
`DataProcReg`, `BranchExcSys`), dead-draw / `EndOfDecode` / GPR+SP / NZCV lemmas.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.FormsStep.IntKit

/-! ## Top-level dispatch & certified segment routing -/

/-- Top-level dispatch from `__DecodeA64` to `__DecodeA64_DataProcImm` (`28:26 = 100`). -/
theorem decodeTop_dataProcImm {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (htop : word &&& 0x1C000000#32 = 0x10000000#32) :
    (__DecodeA64 (real := real) pc word : SailM Unit) = __DecodeA64_DataProcImm pc word := by
  have tag_26_3 :
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28 26) = 4#3 :=
    sliceOfMask (lo := 26) (len := 3) htop (by decide)
  have h25_4 :
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 0#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 1#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 2#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 3#4 := by
    have hlo : (Sail.BitVec.castWidth (m := 4)
        (Sail.BitVec.extractLsb word 28 25)).toNat / 2 = 4 := by
      have h1 := congrArg BitVec.toNat tag_26_3
      simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
        BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h1 ⊢
      omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have h1 := congrArg BitVec.toNat h <;>
      simp only [BitVec.toNat_ofNat] at h1 <;> omega
  rw [ArmFull.Functions.__DecodeA64]
  simp only [Bool.and_eq_true, beq_iff_eq, h25_4.1, h25_4.2.1, h25_4.2.2.1, h25_4.2.2.2,
    tag_26_3, and_false, ↓reduceIte]

theorem top_of_mask {word mask value topMask topVal : BitVec 32}
    (pinned : word &&& mask = value)
    (hmask : mask &&& topMask = topMask) (hval : value &&& topMask = topVal) :
    word &&& topMask = topVal := by
  calc
    word &&& topMask = word &&& (mask &&& topMask) := by rw [hmask]
    _ = (word &&& mask) &&& topMask := by rw [BitVec.and_assoc]
    _ = value &&& topMask := by rw [pinned]
    _ = topVal := hval

/-- Certified routing through `DataProcImm.Whole` for any arm in `Whole.entries`. -/
theorem decodeCertified_dataProcImm {real : Type} [Sail.SailReal real]
    (pc : Int) {word mask value : BitVec 32} (s : State)
    (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (hmask : mask &&& 0x1C000000#32 = 0x1C000000#32)
    (hval : value &&& 0x1C000000#32 = 0x10000000#32)
    (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment [Groups.DataProcImm.Whole.routes] 0 mask value none target
      excluded = true)
    (winner : (Groups.DataProcImm.Whole.entries pc word).find? (fun row => row.route.see == target)
      = some arm) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } := by
  rw [decodeTop_dataProcImm pc (top_of_mask pinned hmask hval),
    Groups.DataProcImm.Whole.exactSegment, runTerminal_eq]
  have hseg :
      runSegments terminalFallback ([Groups.DataProcImm.Whole.entries pc word].map
        (runSegment word)) s =
        arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
    findCertifiedSegment [Groups.DataProcImm.Whole.entries pc word] 0 Nat.zero_lt_one
      terminalFallback s none target arm pinned (fun _ h => by cases h) ready excluded rejects
      (by simpa only [List.map_cons, List.map_nil, Groups.DataProcImm.Whole.entries_routes] using
        certificate)
      winner
  simpa only [List.map_cons, List.map_nil] using hseg


/-- Top-level dispatch from `__DecodeA64` to `__DecodeA64_DataProcReg` (`27:25 = 101`). -/
theorem decodeTop_dataProcReg {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (htop : word &&& 0x0E000000#32 = 0x0A000000#32) :
    (__DecodeA64 (real := real) pc word : SailM Unit) = __DecodeA64_DataProcReg pc word := by
  have tag_25_3 :
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 27 25) = 5#3 :=
    sliceOfMask (lo := 25) (len := 3) htop (by decide)
  have h1 := congrArg BitVec.toNat tag_25_3
  simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h1
  have h25_4 :
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 0#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 1#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 2#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 3#4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have h2 := congrArg BitVec.toNat h <;>
      simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
        BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h2 <;>
      omega
  have h26_3 :
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28 26) ≠ 4#3 ∧
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28 26) ≠ 5#3 := by
    refine ⟨?_, ?_⟩ <;> intro h <;> have h2 := congrArg BitVec.toNat h <;>
      simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
        BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h2 <;>
      omega
  have h25_1 : Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 25 25) ≠ 0#1 := by
    intro h; have h2 := congrArg BitVec.toNat h
    simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
      BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h2
    omega
  rw [ArmFull.Functions.__DecodeA64]
  simp only [Bool.and_eq_true, beq_iff_eq, h25_4.1, h25_4.2.1, h25_4.2.2.1, h25_4.2.2.2,
    h26_3.1, h26_3.2, h25_1, tag_25_3, and_false, ↓reduceIte]

/-- Certified routing through `DataProcReg.Whole` for any arm in `Whole.entries`. -/
theorem decodeCertified_dataProcReg {real : Type} [Sail.SailReal real]
    (pc : Int) {word mask value : BitVec 32} (s : State)
    (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (hmask : mask &&& 0x0E000000#32 = 0x0E000000#32)
    (hval : value &&& 0x0E000000#32 = 0x0A000000#32)
    (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment [Groups.DataProcReg.Whole.routes] 0 mask value none target
      excluded = true)
    (winner : (Groups.DataProcReg.Whole.entries pc word).find? (fun row => row.route.see == target)
      = some arm) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } := by
  rw [decodeTop_dataProcReg pc (top_of_mask pinned hmask hval),
    Groups.DataProcReg.Whole.exactSegment, runTerminal_eq]
  have hseg :
      runSegments terminalFallback ([Groups.DataProcReg.Whole.entries pc word].map
        (runSegment word)) s =
        arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
    findCertifiedSegment [Groups.DataProcReg.Whole.entries pc word] 0 Nat.zero_lt_one
      terminalFallback s none target arm pinned (fun _ h => by cases h) ready excluded rejects
      (by simpa only [List.map_cons, List.map_nil, Groups.DataProcReg.Whole.entries_routes] using
        certificate)
      winner
  simpa only [List.map_cons, List.map_nil] using hseg

/-- Top-level dispatch from `__DecodeA64` to `__DecodeA64_BranchExcSys` (`28:26 = 101`). -/
theorem decodeTop_branchExcSys {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (htop : word &&& 0x1C000000#32 = 0x14000000#32) :
    (__DecodeA64 (real := real) pc word : SailM Unit) = __DecodeA64_BranchExcSys pc word := by
  have tag_26_3 :
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28 26) = 5#3 :=
    sliceOfMask (lo := 26) (len := 3) htop (by decide)
  have h1 := congrArg BitVec.toNat tag_26_3
  simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h1
  have h25_4 :
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 0#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 1#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 2#4 ∧
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) ≠ 3#4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have h2 := congrArg BitVec.toNat h <;>
      simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb, BitVec.extractLsb,
        BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, ↓reduceDIte] at h2 <;>
      omega
  have hne4 : Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28 26) ≠ 4#3 := by
    rw [tag_26_3]; decide
  rw [ArmFull.Functions.__DecodeA64]
  simp only [Bool.and_eq_true, beq_iff_eq, h25_4.1, h25_4.2.1, h25_4.2.2.1, h25_4.2.2.2,
    tag_26_3, show (5#3 = 4#3) = False by decide, and_false, ↓reduceIte]

/-- Certified routing through `BranchExcSys.Whole` for any arm in `Whole.entries`. -/
theorem decodeCertified_branchExcSys {real : Type} [Sail.SailReal real]
    (pc : Int) {word mask value : BitVec 32} (s : State)
    (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (hmask : mask &&& 0x1C000000#32 = 0x1C000000#32)
    (hval : value &&& 0x1C000000#32 = 0x14000000#32)
    (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment [Groups.BranchExcSys.Whole.routes] 0 mask value none target
      excluded = true)
    (winner : (Groups.BranchExcSys.Whole.entries pc word).find? (fun row => row.route.see == target)
      = some arm) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } := by
  rw [decodeTop_branchExcSys pc (top_of_mask pinned hmask hval),
    Groups.BranchExcSys.Whole.exactSegment, runTerminal_eq]
  have hseg :
      runSegments terminalFallback ([Groups.BranchExcSys.Whole.entries pc word].map
        (runSegment word)) s =
        arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
    findCertifiedSegment [Groups.BranchExcSys.Whole.entries pc word] 0 Nat.zero_lt_one
      terminalFallback s none target arm pinned (fun _ h => by cases h) ready excluded rejects
      (by simpa only [List.map_cons, List.map_nil, Groups.BranchExcSys.Whole.entries_routes] using
        certificate)
      winner
  simpa only [List.map_cons, List.map_nil] using hseg

/-! ## Dead-draw & `Prog.bump` helpers -/

theorem dead_undef_bv_map_bind {α β : Type} (site w : Nat) (f : BitVec w → α) (m : SailM β)
    (s : State) :
    ((do let l ← occLabel site; f <$> undefined_bitvector_at l w) >>= fun _ => m) s =
    m (bumpState site s) := by
  simp only [Bind.bind, EStateM.bind, occLabel, Functor.map, EStateM.map, undefined_bitvector_at,
    PreSail.undefined_bitvector_at, bumpState]
  rfl

theorem dead_undef_bv_match {β : Type} (site w : Nat) (f : SailM β)
    (s : State) :
    (match
      match occLabel site s with
      | .ok a s => undefined_bitvector_at a w s
      | .error e s => .error e s with
    | .ok _ s => f s
    | .error e s => .error e s) = f (bumpState site s) := rfl

theorem occLabel_undef_bv (site w : Nat) (s : State) :
    (match occLabel site s with
    | .ok a s => undefined_bitvector_at a w s
    | .error e s => .error e s) =
    .ok (s.choiceState.1 (.occ site (s.choiceOcc.getD site 0)) (.bitvector w)) (bumpState site s)
        := rfl

theorem dead_undef_bv_ebind {β : Type} (site w : Nat) (m : SailM β) (s : State) :
    EStateM.bind (EStateM.bind (occLabel site) (fun l => undefined_bitvector_at l w))
      (fun _ => m) s = m (bumpState site s) := rfl

theorem dead_undef_bv_bind {β : Type} (site w : Nat) (m : SailM β) (s : State) :
    ((do let l ← occLabel site; undefined_bitvector_at l w) >>= fun _ => m) s =
    m (bumpState site s) := by
  simp only [Bind.bind, EStateM.bind, occLabel, undefined_bitvector_at,
    PreSail.undefined_bitvector_at, bumpState]
  rfl

theorem dead_undef_bool_bind {β : Type} (site : Nat) (m : SailM β) (s : State) :
    ((do let l ← occLabel site; undefined_bool_at l ()) >>= fun _ => m) s =
    m (bumpState site s) := by
  simp only [Bind.bind, EStateM.bind, occLabel, undefined_bool_at, PreSail.undefined_bool_at,
    bumpState]
  rfl

theorem dead_internal_pick_bind {α β : Type} (site : Nat) (a : α) (xs : List α)
    (m : SailM β) (s : State) :
    ((do let l ← occLabel site; internal_pick_at (l.child 0) (a :: xs)) >>= fun _ => m) s =
    m (bumpState site s) := by
  rfl

theorem bumpsState_singleton (site : Nat) (s : State) :
    BtiStep.bumpsState [site] s = bumpState site s := rfl

theorem prog_setRegs_done_run (f : State → Regs → Regs) (fp : Footprint) (s : State) :
    (Prog.setRegs f fp .done).run s = .ok () { s with regs := f s s.regs } := rfl

theorem prog_bump_run (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl

/-! ## Fast `PSTATE` / GPR / SP helpers (never unfold 60-field `Regs`) -/

theorem fld_eq (w : BitVec 32) (k m : Nat) : fld w k m = w.extractLsb' k m := rfl

theorem extract_append_zero {a b : Nat} (hi : BitVec a) (lo : BitVec b) :
    (hi +++ lo).extractLsb' 0 b = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi', decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

theorem extract_append_hi {a b : Nat} (hi : BitVec a) (lo : BitVec b) (k m : Nat) (hk : b ≤ k) :
    (hi +++ lo).extractLsb' k m = hi.extractLsb' (k - b) m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have hge : ¬(k + i < b) := by omega
  have hsub : k + i - b = k - b + i := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi', decide_true, Bool.true_and, hge, ↓reduceIte, hsub]

theorem extract_append_lo {a b : Nat} (hi : BitVec a) (lo : BitVec b) (k m : Nat)
    (hkm : k + m ≤ b) :
    (hi +++ lo).extractLsb' k m = lo.extractLsb' k m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have hlt : k + i < b := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi', decide_true, Bool.true_and, hlt, ↓reduceIte]

theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by revert b; decide

theorem writeReg_pstate (p : ProcState) (s : State) :
    writeReg Register.PSTATE p s = .ok () { s with regs := { s.regs with PSTATE := p } } := rfl

theorem readReg_pstate (s : State) :
    readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl

def writeX64 (d : BitVec 5) (v : BitVec 64) (r : Regs) : Regs :=
  if d.toNat = 31 then r
  else { r with gpr := r.gpr.setIfInBounds d.toNat v }

def setNZCV (nzcv : BitVec 4) (r : Regs) : Regs :=
  { r with PSTATE := { r.PSTATE with
      N := Sail.BitVec.extractLsb nzcv 3 3
      Z := Sail.BitVec.extractLsb nzcv 2 2
      C := Sail.BitVec.extractLsb nzcv 1 1
      V := Sail.BitVec.extractLsb nzcv 0 0 } }

def writeDst (S : Bool) (d : BitVec 5) (v : BitVec 64) (r : Regs) : Regs :=
  if d.toNat = 31 ∧ !S then { r with SP_EL0 := v }
  else writeX64 d v r

theorem setNZCV_sail (nzcv : BitVec 4) (s : State) :
    (do
      let w0 ← readReg Register.PSTATE
      let w0 := { w0 with N := Sail.BitVec.extractLsb nzcv 3 3 }
      writeReg Register.PSTATE w0
      let w1 ← readReg Register.PSTATE
      let w1 := { w1 with Z := Sail.BitVec.extractLsb nzcv 2 2 }
      writeReg Register.PSTATE w1
      let w2 ← readReg Register.PSTATE
      let w2 := { w2 with C := Sail.BitVec.extractLsb nzcv 1 1 }
      writeReg Register.PSTATE w2
      let w3 ← readReg Register.PSTATE
      let w3 := { w3 with V := Sail.BitVec.extractLsb nzcv 0 0 }
      writeReg Register.PSTATE w3) s =
    .ok () { s with regs := setNZCV nzcv s.regs } := by
  simp only [Bind.bind, EStateM.bind, readReg_pstate, writeReg_pstate, setNZCV]

theorem readXOrSP64_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
    (Rn : BitVec 5) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if (Rn.toNat == 31) = true then SP_read () else X_read Rn.toNat 64) s =
    .ok (if Rn.toNat = 31 then s.regs.SP_EL0 else s.regs.gpr[Rn.toNat]?.getD 0) s := by
  by_cases h : Rn.toNat = 31
  · simp only [h, beq_self_eq_true, ↓reduceIte, hSp.sp_read_el0 s hel0]
  · have hbeq : (Rn.toNat == 31) = false := beq_false_of_ne h
    simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte, hGpr.x_read64_total_spec Rn.toNat s Rn.isLt]

theorem readXOrSP32_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
    (Rn : BitVec 5) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if (Rn.toNat == 31) = true then
      (fun v => Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb v 31 0)) <$> SP_read ()
     else X_read Rn.toNat 32) s =
    .ok (Sail.BitVec.extractLsb
      (if Rn.toNat = 31 then s.regs.SP_EL0 else s.regs.gpr[Rn.toNat]?.getD 0) 31 0) s := by
  by_cases h : Rn.toNat = 31
  · simp only [h, beq_self_eq_true, ↓reduceIte, Functor.map, EStateM.map, hSp.sp_read_el0 s hel0,
      Sail.BitVec.castWidth, ↓reduceDIte]
  · have hbeq : (Rn.toNat == 31) = false := beq_false_of_ne h
    simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte, hGpr.x_read32_total_spec Rn.toNat s Rn.isLt]
    rfl

theorem writeXOrSP64_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hSpSet : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
    (S : Bool) (Rd : BitVec 5) (v : BitVec 64) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if ((Rd.toNat == 31) && !S) = true then SP_set (Sail.BitVec.zeroExtend v 64)
     else X_set Rd.toNat 64 v) s =
    .ok () { s with regs := writeDst S Rd v s.regs } := by
  by_cases h : Rd.toNat = 31
  · cases S
    · simp only [h, beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte,
        hSpSet.sp_set_el0 _ s hel0, writeDst, and_self]
      rfl
    · simp only [h, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        writeDst, writeX64, and_false]
      rw [← h, hGpr.x_write64_total_spec Rd.toNat v s Rd.isLt]; simp [h]
  · have hbeq : (Rd.toNat == 31) = false := beq_false_of_ne h
    simp only [h, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hGpr.x_write64_total_spec Rd.toNat v s Rd.isLt, writeDst, writeX64, false_and]

theorem writeXOrSP32_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hSpSet : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
    (S : Bool) (Rd : BitVec 5) (v : BitVec 32) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if ((Rd.toNat == 31) && !S) = true then SP_set (Sail.BitVec.zeroExtend v 64)
     else X_set Rd.toNat 32 v) s =
    .ok () { s with regs := writeDst S Rd (Sail.BitVec.zeroExtend v 64) s.regs } := by
  by_cases h : Rd.toNat = 31
  · cases S
    · simp only [h, beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte,
        hSpSet.sp_set_el0 _ s hel0, writeDst, and_self]
    · simp only [h, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        writeDst, writeX64, and_false]
      rw [← h, hGpr.x_write32_total_spec Rd.toNat v s Rd.isLt]; simp [h]
  · have hbeq : (Rd.toNat == 31) = false := beq_false_of_ne h
    simp only [h, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hGpr.x_write32_total_spec Rd.toNat v s Rd.isLt, writeDst, writeX64, false_and]


theorem readReg_pc (s : State) :
    readReg Register._PC s = .ok s.regs._PC s := rfl

def rd64 (n : BitVec 5) (r : Regs) : BitVec 64 :=
  if n.toNat = 31 then 0 else r.gpr[n.toNat]?.getD 0

def rd32 (n : BitVec 5) (r : Regs) : BitVec 32 :=
  BitVec.setWidth 32 (rd64 n r)

theorem x_read64_rd64 [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (n : BitVec 5) (s : State) :
    X_read (n.toNat : Int) 64 s = .ok (rd64 n s.regs) s :=
  hGpr.x_read64_total_spec n.toNat s n.isLt

theorem x_read32_rd32 [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (n : BitVec 5) (s : State) :
    X_read (n.toNat : Int) 32 s = .ok (rd32 n s.regs) s := by
  rw [hGpr.x_read32_total_spec n.toNat s n.isLt]
  unfold rd32 rd64
  by_cases h : n.toNat = 31 <;> simp only [h, ↓reduceIte, BitVec.extractLsb, BitVec.extractLsb',
      Nat.shiftRight_zero] <;> rfl

theorem x_write64_writeX64 [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (d : BitVec 5) (v : BitVec 64) (s : State) :
    X_set (d.toNat : Int) 64 v s = .ok () { s with regs := writeX64 d v s.regs } := by
  rw [hGpr.x_write64_total_spec d.toNat v s d.isLt]
  unfold writeX64
  by_cases h : d.toNat = 31 <;> simp [h]

theorem x_write32_writeX64 [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (d : BitVec 5) (v : BitVec 32) (s : State) :
    X_set (d.toNat : Int) 32 v s =
      .ok () { s with regs := writeX64 d (Sail.BitVec.zeroExtend v 64) s.regs } := by
  rw [hGpr.x_write32_total_spec d.toNat v s d.isLt]
  unfold writeX64
  by_cases h : d.toNat = 31 <;> simp [h]

theorem readXOrSP32_bind_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
    (Rn : BitVec 5) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if (Rn.toNat == 31) = true then
      EStateM.bind (SP_read ()) fun w__0 =>
        EStateM.pure (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb w__0 31 0))
     else EStateM.map Sail.BitVec.castWidth (X_read (Rn.toNat : Int) 32)) s =
    .ok (Sail.BitVec.extractLsb
      (if Rn.toNat = 31 then s.regs.SP_EL0 else s.regs.gpr[Rn.toNat]?.getD 0) 31 0) s := by
  by_cases h : Rn.toNat = 31
  · simp only [h, beq_self_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure,
      hSp.sp_read_el0 s hel0, Sail.BitVec.castWidth, ↓reduceDIte]
  · have hbeq : (Rn.toNat == 31) = false := beq_false_of_ne h
    simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte, EStateM.map,
      hGpr.x_read32_total_spec Rn.toNat s Rn.isLt, Sail.BitVec.castWidth, ↓reduceDIte]
    rfl

theorem readXOrSP64_bind_spec [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
    (Rn : BitVec 5) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if (Rn.toNat == 31) = true then
      EStateM.bind (SP_read ()) fun w__0 =>
        EStateM.pure (Sail.BitVec.castWidth (m := 64) (Sail.BitVec.extractLsb w__0 63 0))
     else EStateM.map Sail.BitVec.castWidth (X_read (Rn.toNat : Int) 64)) s =
    .ok (if Rn.toNat = 31 then s.regs.SP_EL0 else s.regs.gpr[Rn.toNat]?.getD 0) s := by
  by_cases h : Rn.toNat = 31
  · simp only [h, beq_self_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure,
      hSp.sp_read_el0 s hel0, Sail.BitVec.castWidth, ↓reduceDIte]
    exact congrArg (fun v => EStateM.Result.ok v s)
      (by simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb'])
  · have hbeq : (Rn.toNat == 31) = false := beq_false_of_ne h
    simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte, EStateM.map,
      hGpr.x_read64_total_spec Rn.toNat s Rn.isLt, Sail.BitVec.castWidth, ↓reduceDIte]

end IsaWitness.ModelIface.Decode.FormsStep.IntKit

