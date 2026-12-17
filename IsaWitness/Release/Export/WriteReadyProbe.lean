/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.IscSealWitnessStart
public import IsaWitness.Release.Export.KitStoreUMem

/-!
# `WriteReady` is satisfiable (D2049 store-kit probe)

`stW`: the isCanonical entry state `IscSealWitness.stS` with one more level-3 leaf, at `0x3008`:
VA `0x1000` maps to PA `0x21000`, EL0 read/write (`AP = 01`), `UXN`, access flag set, inner
shareable, `AttrIndx 0` (the code page's Normal memory). At `stW` the store kits' per-state
obligation holds: `WriteReady` of an 8-byte EL0 GPR store to VA `0x1000`, for every descriptor
draw `D` (`writeReady`). The registers are `stS`'s.

Not backing evidence: `WriteReady` is translation, permissions and plan only. PA `0x21000` is not
in `stW.mem` at all; that the target PA is backed RAM is a deployment fact (D-LINUXMAP
`dataBacked`, M-MEMCOVER), not something this probe shows.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace IsaWitness.Release.Export.WriteReadyProbe
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.IscSealWitness
open Sail ArmFull ArmFull.Functions

/-- The data page's leaf: PA `0x21000`, UXN, AF, SH = 11, AP = 01 (EL0 read/write), page. -/
def dataLeaf : BitVec 64 := 0x0040000000021743#64

/-- Physical memory: `stS`'s, with the data leaf at `0x3008`. -/
def byteW (x : Nat) : BitVec 8 :=
  if 0x3008 ≤ x ∧ x < 0x3010 then dataLeaf.extractLsb' ((x - 0x3008) * 8) 8 else byteC x

/-- The leaf's byte addresses. -/
def leafAt : List Nat := (List.range 8).map (0x3008 + ·)

/-- The probe state. -/
def stW : State :=
  { stS with mem := leafAt.foldl (fun m x => m.insert x (byteW x)) stS.mem }

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byteW j)) m).get? x =
      if x ∈ l then some (byteW x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem in_leafAt (x : Nat) : x ∈ leafAt ↔ 0x3008 ≤ x ∧ x < 0x3010 := by
  simp only [leafAt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro h; exact ⟨x - 0x3008, by omega, by omega⟩

theorem lookupW (x : Nat) :
    stW.mem.get? x = if 0x3008 ≤ x ∧ x < 0x3010 then some (byteW x) else stS.mem.get? x := by
  unfold stW
  dsimp only
  rw [lookup_aux]
  simp only [in_leafAt]

theorem memW : memOf stW = byteW := by
  funext x
  change stW.mem.getD x 0 = _
  have hs : stS.mem.getD x 0 = byteC x := congrFun mem x
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?] at hs ⊢
  rw [lookupW]
  split
  · rfl
  · rename_i h
    rw [hs]; unfold byteW; rw [if_neg h]

/-- The table pages are present in `stW`. -/
theorem tables (x : Nat) (h : x < 0x4000) : (stW.mem.get? x).isSome := by
  rw [lookupW]
  split
  · rfl
  · rw [lookup, if_pos ((IsaWitness.Release.L6.L3A.W11.in_ram x).mpr (.inl h))]; rfl

/-- The 8-byte EL0 data write of VA `0x1000 + i`. -/
abbrev wAcc : Access := ⟨false, false, true, true⟩

/-- The store's access descriptor (`CreateAccDescGPR` at EL0, draw `D`). -/
abbrev accW (D : AccessDescriptor) : AccessDescriptor :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D stW.regs

/-- The fields `WriteReady` reads do not depend on the draw. -/
theorem accW_draw (D : AccessDescriptor) : (accW D).el = (accW default).el ∧
    (accW D).ss = (accW default).ss ∧ (accW D).transactional = (accW default).transactional ∧
    (accW D).write = (accW default).write ∧ (accW D).read = (accW default).read ∧
    accessOf (accW D) true = accessOf (accW default) true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Byte `i`: the write hits PA `0x21000 + i` with no update; every walk read is in the tables. -/
def okW (c : Cfg) (i : Nat) : Bool :=
  (match okResult (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)) with
    | some (pa, u) => pa == 0x21000 + i && u.isNone
    | none => false) &&
  (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)).reads.all
    (fun a => decide (a + 8 ≤ 0x4000))

def chkW : Option Cfg → Bool
  | some c => (List.range 8).all (okW c) &&
      runVal (AArch64_S1Enabled c.regime .AccessType_GPR) stW == some true
  | none => false

section
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem chkW_ok : chkW (cfgAt stW 0x1000#64) = true := by decide +kernel

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private theorem curNS : isSomeNS (runVal (CurrentSecurityState ()) stW) = true := by decide +kernel
private theorem accDef : (accW default).el = EL0 ∧ isSomeNS (some (accW default).ss) = true ∧
    (accW default).transactional = false ∧ (accW default).write = true ∧
    (accW default).read = false := by decide +kernel
private theorem accessDef : (accessOf (accW default) true).fetch = false ∧
    (accessOf (accW default) true).read = false ∧ (accessOf (accW default) true).write = true ∧
    (accessOf (accW default) true).aligned = true := by decide +kernel
private theorem gen : runVal (AArch64_GenerateDebugExceptions ()) stW = some true ∨
    runVal (AArch64_GenerateDebugExceptions ()) stW = some false := by decide +kernel
private theorem halt : runVal (HaltOnBreakpointOrWatchpoint ()) stW = some false := by
  decide +kernel
private theorem mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stW.regs) = 0#1 := by
  decide +kernel
private theorem align : runVal (AlignmentEnforced ()) stW = some false := by decide +kernel
private theorem little : runVal (BigEndian .AccessType_GPR) stW = some false := by decide +kernel
private theorem feats :
    featureAt stW.regs .FEAT_LSE2 = true ∧ featureAt stW.regs .FEAT_MTE2 = false ∧
    featureAt stW.regs .FEAT_AA64EL0 = true ∧ featureAt stW.regs .FEAT_AA32EL1 = false ∧
    featureAt stW.regs .FEAT_AA32EL2 = false ∧ featureAt stW.regs .FEAT_AA32EL3 = false := by
  decide +kernel
private theorem pst : stW.regs.PSTATE.EL = 0#2 ∧ stW.regs.PSTATE.nRW = 0#1 ∧
    Register.SPESampleInFlight.get stW.regs = false := by decide +kernel

end

theorem bit55All : ∀ i < 8, (0x1000#64 + BitVec.ofNat 64 i).getLsbD 55 = false := by decide

theorem bit55 (i : Nat) (hi : i < 8) : (0x1000#64 + BitVec.ofNat 64 i).getLsbD 55 = false :=
  bit55All i hi

/-- The plan: byte `i` to PA `0x21000 + i`, no descriptor update. -/
def planW : List (Nat × Option LeafUpdate) := (List.range 8).map fun i => (0x21000 + i, none)

/-- **`WriteReady` at `stW`**: an 8-byte EL0 GPR store to VA `0x1000`, any descriptor draw. -/
theorem writeReady (D : AccessDescriptor) :
    IsaWitness.Std.Leak.WriteReady stW 0x1000#64
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D stW.regs) 8 false false
    := by
  obtain ⟨c, hc⟩ : ∃ c, cfgAt stW 0x1000#64 = some c := by
    have h := chkW_ok
    cases e : cfgAt stW 0x1000#64 with
    | none => rw [e] at h; cases h
    | some c => exact ⟨c, rfl⟩
  have h := chkW_ok
  rw [hc] at h
  simp only [chkW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hall, hs1⟩ := h
  have hcfg : ∀ i < 8, cfgAt stW (0x1000#64 + BitVec.ofNat 64 i) = some c := fun i hi => by
    rw [SvebViewKeep.cfgAt_sameHalf stW _ 0x1000#64 (by rw [bit55 i hi]; decide)]; exact hc
  have hreads : ∀ i < 8, ∀ a ∈ (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)).reads,
      a + 8 ≤ 0x4000 := fun i hi a ha => by
    have k := hall i hi
    simp only [okW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k
    exact k.2 a ha
  have hw : ∀ i < 8, okResult (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)) =
      some (0x21000 + i, none) := fun i hi => by
    have k := (Bool.and_eq_true_iff.mp (hall i hi)).1
    rcases e : okResult (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)) with
      _ | ⟨pa, u⟩
    · rw [e] at k; cases k
    · rw [e] at k
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at k
      obtain ⟨rfl, rfl⟩ := k
      rfl
  obtain ⟨dEl, dSs, dTr, dW, dR, dAcc⟩ := accW_draw D
  obtain ⟨eEl, eSs, eTr, eW, eR⟩ := accDef
  have ns : (accW D).ss = .SS_NonSecure := by rw [dSs]; exact Option.some.inj (eq_of_isSomeNS eSs)
  have hacc : accessOf (accW D) true = wAcc := by
    rw [dAcc]
    obtain ⟨f1, f2, f3, f4⟩ := accessDef
    cases h : accessOf (accW default) true
    rw [h] at f1 f2 f3 f4
    simp only at f1 f2 f3 f4
    rw [f1, f2, f3, f4]
  obtain ⟨lse2, mte2, aa64, a1, a2, a3⟩ := feats
  obtain ⟨el, nrw, spe⟩ := pst
  have scope : ∀ i < 8, InScope stW (0x1000#64 + BitVec.ofNat 64 i)
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D stW.regs) c :=
    fun i hi => by
      refine ⟨hcfg i hi, dEl.trans eEl, ns, .inl rfl,
        ⟨dTr.trans eTr, rfl, rfl, rfl, rfl, rfl⟩,
        hs1, el, nrw, aa64, ⟨a1, a2, a3⟩, ?_, spe, ?_, ?_⟩
      · rw [ns]; exact eq_of_isSomeNS curNS
      · rcases gen with g | g
        · exact ⟨⟨true, g, .inr mde⟩, halt⟩
        · exact ⟨⟨false, g, .inr mde⟩, halt⟩
      · intro a ha j hj
        rw [memW, hacc] at ha
        have hb := hreads i hi a ha
        refine ⟨tables _ (by omega), ?_, ?_⟩
        · rw [show (a + j) >>> 16 = 0 by rw [Nat.shiftRight_eq_div_pow]; omega]; decide
        · rw [show (a + j) >>> 16 = 0 by rw [Nat.shiftRight_eq_div_pow]; omega]; decide
  have hal : Mem.Store.isAligned 0x1000#64 8 = true := by decide
  have plan : ArchExport.Mem.Store.writePlan stW 0x1000#64 8 = some planW := by
    unfold ArchExport.Mem.Store.writePlan ArchExport.Mem.Store.writeAt?
    rw [hal, memW]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.mapM_cons, List.mapM_nil, hcfg 0 (by decide), hcfg 1 (by decide),
      hcfg 2 (by decide), hcfg 3 (by decide), hcfg 4 (by decide), hcfg 5 (by decide),
      hcfg 6 (by decide), hcfg 7 (by decide), Option.bind_eq_bind, Option.bind_some]
    simp only [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
      hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]
    rfl
  have planMem : ∀ p ∈ planW, ∃ k < 8, p = (0x21000 + k, none) := fun p hp => by
    simp only [planW, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact ⟨k, hk, rfl⟩
  refine ⟨c, planW, by simpa using scope 0 (by decide),
    ⟨.inl rfl, dW.trans eW, dR.trans eR, rfl, rfl, rfl⟩,
    ⟨lse2, mte2, align⟩, .inr (.inr (.inr (.inl rfl))), (fun h => by cases h), scope, plan,
    ⟨?_, ?_, ?_⟩, little, (fun h => by cases h), (by decide), (by decide)⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := planMem p hp
    unfold isMMIO
    rw [show (0x21000 + k) >>> 16 = 2 by rw [Nat.shiftRight_eq_div_pow]; omega]
    decide
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := planMem p hp
    show 0x21000 + k + 1 ≤ 2 ^ 56
    omega
  · intro i hi c' hc' a ha j hj p hp
    rw [hcfg i hi] at hc'
    cases hc'
    rw [memW, hacc] at ha
    have hb := hreads i hi a ha
    obtain ⟨k, hk, rfl⟩ := planMem p hp
    show 0x21000 + k ≠ a + j
    omega

/-- The probe as an `∃`: a concrete state, address and size at which the store kits' per-state
`WriteReady` obligation holds for every descriptor draw. -/
theorem writeReady_witness : ∃ (s : State) (va : BitVec 64), ∀ D : AccessDescriptor,
    IsaWitness.Std.Leak.WriteReady s va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D s.regs) 8 false false :=
  ⟨stW, 0x1000#64, writeReady⟩

end IsaWitness.Release.Export.WriteReadyProbe
