/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.KeyedSys
public import IsaWitness.Forms.Export.Inventory

/-! Keyed MRS and MSR bodies for flat execution. The signed inventory is unchanged. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.KeyedSys
open Sail ArmFull IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.Forms.System.Missing11
set_option autoImplicit false
set_option maxRecDepth 4096

theorem select_spec (dir : SysDir) (key : BitVec 16) (rt : BitVec 5) (op : UserSysOp) :
    select dir key rt = some op ↔
      ∃ u : UserSysReg, u.key = key ∧ (dir = .read ∨ u.writable = true) ∧
        op = operation dir u rt := by
  constructor
  · intro h
    obtain ⟨u, hit, eq⟩ := Option.map_eq_some_iff.mp h
    have ok := List.find?_some hit
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at ok
    exact ⟨u, ok.1, ok.2, eq.symm⟩
  · rintro ⟨u, rfl, allowed, rfl⟩
    cases dir <;> cases u <;> first | rfl | simp [UserSysReg.writable] at allowed

theorem select_row (row : SysRow) (rt : BitVec 5) :
    ∃ op, select row.dir row.key rt = some op := by
  obtain ⟨u, key, ok⟩ := row.el0
  exact ⟨_, (select_spec ..).mpr ⟨u, key, ok, rfl⟩⟩

theorem select_run (row : SysRow) (rt : BitVec 5) {op : UserSysOp}
    (hit : select row.dir row.key rt = some op) : op.run = row.run rt := by
  obtain ⟨u, key, _, rfl⟩ := (select_spec ..).mp hit
  unfold SysRow.run SysRow.op0 SysRow.op1 SysRow.crn SysRow.crm SysRow.op2
  rw [← key]
  cases row.dir <;> rfl

def word (dir : SysDir) (key : BitVec 16) (rt : BitVec 5) : BitVec 32 :=
  ((if dir = .read then 1705#11 else 1704#11) +++ key) +++ rt

theorem classify_word (dir : SysDir) (key : BitVec 16) (rt : BitVec 5) :
    classifyWord (word dir key rt) = select dir key rt := by
  let code := if dir = .read then 1705#11 else 1704#11
  have hi : (word dir key rt).extractLsb' 21 11 = code :=
    (BitVec.extractLsb'_append_eq_of_le (xhi := code +++ key) (xlo := rt)
      (start := 21) (len := 11) (by decide)).trans BitVec.extractLsb'_append_eq_left
  have mid : (word dir key rt).extractLsb' 5 16 = key :=
    (BitVec.extractLsb'_append_eq_of_le (xhi := code +++ key) (xlo := rt)
      (start := 5) (len := 16) (by decide)).trans BitVec.extractLsb'_append_eq_right
  have lo : (word dir key rt).extractLsb' 0 5 = rt :=
    BitVec.extractLsb'_append_eq_right (a := code +++ key)
  unfold classifyWord
  rw [hi, mid, lo]
  cases dir <;> rfl

/-- Exact word characterization, including the opcode, all selector bits and Rt. -/
theorem classifyWord_spec (w : BitVec 32) (op : UserSysOp) :
    classifyWord w = some op ↔
      ∃ (dir : SysDir) (u : UserSysReg) (rt : BitVec 5),
        w = word dir u.key rt ∧ (dir = .read ∨ u.writable = true) ∧
          op = operation dir u rt := by
  constructor
  · have recover : (w.extractLsb' 21 11 +++ w.extractLsb' 5 16) +++ w.extractLsb' 0 5 = w := by
      rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
      exact BitVec.extractLsb'_append_extractLsb'
    unfold classifyWord
    dsimp only
    split
    · rename_i code
      intro hit
      obtain ⟨u, key, ok, eq⟩ := (select_spec ..).mp hit
      rw [code, ← key] at recover
      exact ⟨.read, u, _, recover.symm, ok, eq⟩
    · split
      · rename_i code
        intro hit
        obtain ⟨u, key, ok, eq⟩ := (select_spec ..).mp hit
        rw [code, ← key] at recover
        exact ⟨.write, u, _, recover.symm, ok, eq⟩
      · intro h; cases h
  · rintro ⟨dir, u, rt, rfl, ok, rfl⟩
    rw [classify_word]
    exact (select_spec ..).mpr ⟨u, rfl, ok, rfl⟩

theorem classify_row (row : SysRow) (rt : BitVec 5) :
    ∃ op, classifyWord (word row.dir row.key rt) = some op ∧ op.run = row.run rt := by
  rw [classify_word]
  obtain ⟨op, hit⟩ := select_row row rt
  exact ⟨op, hit, select_run row rt hit⟩

def pack (o : BitVec 1) (b : BitVec 3) (n m : BitVec 4) (d : BitVec 3) : BitVec 16 :=
  1#1 +++ o +++ b +++ n +++ m +++ d

theorem classify_mrs (x : Mrs.Fields) :
    classifyWord (Mrs.encode x) = select .read (pack x.o0 x.op1 x.crn x.crm x.op2) x.rt := by
  rw [← classify_word]
  change classifyWord
    ((1705#11 +++ 1#1) +++ x.o0 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt) =
    classifyWord ((1705#11 +++ pack x.o0 x.op1 x.crn x.crm x.op2) +++ x.rt)
  simp only [pack, BitVec.append_assoc, BitVec.cast_eq]

theorem classify_msr (x : Msr.Fields) :
    classifyWord (Msr.encode x) = select .write (pack x.o0 x.op1 x.crn x.crm x.op2) x.rt := by
  rw [← classify_word]
  change classifyWord
    ((1704#11 +++ 1#1) +++ x.o0 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt) =
    classifyWord ((1704#11 +++ pack x.o0 x.op1 x.crn x.crm x.op2) +++ x.rt)
  simp only [pack, BitVec.append_assoc, BitVec.cast_eq]

def userBody (bti : Bool) (op : UserSysOp) : Prog :=
  IsaWitness.Forms.Impl.EodCases.eodW bti (.call (fun _ => .userSys op) (fun _ => .done))

def mrsBody (bti : Bool) (x : Mrs.Fields) : Prog :=
  match classifyWord (Mrs.encode x) with
  | some op => userBody bti op
  | none => Mrs.body bti x

def msrBody (bti : Bool) (x : Msr.Fields) : Prog :=
  match classifyWord (Msr.encode x) with
  | some op => userBody bti op
  | none => Msr.body bti x

private theorem parts {v w : Nat} {a c : BitVec v} {b d : BitVec w}
    (eq : a +++ b = c +++ d) : a = c ∧ b = d := by
  have l := congrArg (fun x : BitVec (v + w) => x.extractLsb' w v) eq
  have r := congrArg (fun x : BitVec (v + w) => x.extractLsb' 0 w) eq
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at l
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at r
  exact ⟨l, r⟩

private theorem unpack {u : UserSysReg} {o : BitVec 1} {b d : BitVec 3} {n m : BitVec 4}
    (h : u.key = pack o b n m d) :
    o = 1#1 ∧ b = u.op1 ∧ n = u.crn ∧ m = u.crm ∧ d = u.op2 := by
  have k : u.key = pack 1#1 u.op1 u.crn u.crm u.op2 := by cases u <;> rfl
  have eq := h.symm.trans k
  unfold pack at eq
  obtain ⟨p, hd⟩ := parts eq
  obtain ⟨p, hm⟩ := parts p
  obtain ⟨p, hn⟩ := parts p
  obtain ⟨p, hb⟩ := parts p
  exact ⟨(parts p).2, hb, hn, hm, hd⟩

private theorem eod_congr (bti : Bool) {p q : Prog} (eq : p.run = q.run) :
    (IsaWitness.Forms.Impl.EodCases.eodW bti p).run =
      (IsaWitness.Forms.Impl.EodCases.eodW bti q).run := by
  cases bti
  · exact eq
  · simp only [IsaWitness.Forms.Impl.EodCases.eodW, ↓reduceIte,
      IsaWitness.Forms.Impl.EodCases.bteCall, Prog.run, eq]

private theorem pair_run (a b : SysOp) (op : UserSysOp)
    (eq : op.run = EStateM.bind a.run (fun _ => b.run)) :
    (Prog.call (fun _ => Call.userSys op) (fun _ => .done)).run =
      (sysSeq (.sys a) (.sys b)).run := by
  funext s
  change EStateM.bind op.run (fun _ => pure ()) s =
    EStateM.bind a.run (fun _ => EStateM.bind b.run (fun _ => pure ())) s
  rw [eq]
  cases h : a.run s <;> simp only [EStateM.bind, h]

theorem mrsBody_run (bti : Bool) (x : Mrs.Fields) :
    (mrsBody bti x).run = (Mrs.body bti x).run := by
  unfold mrsBody
  rw [classify_mrs]
  split
  · rename_i op hit
    obtain ⟨u, key, _, rfl⟩ := (select_spec ..).mp hit
    apply eod_congr
    apply pair_run
    obtain ⟨o, b, n, m, d⟩ := unpack key
    rw [o, b, n, m, d]
    cases u <;> rfl
  · rfl

theorem msrBody_run (bti : Bool) (x : Msr.Fields) :
    (msrBody bti x).run = (Msr.body bti x).run := by
  unfold msrBody
  rw [classify_msr]
  split
  · rename_i op hit
    obtain ⟨u, key, _, rfl⟩ := (select_spec ..).mp hit
    apply eod_congr
    apply pair_run
    obtain ⟨o, b, n, m, d⟩ := unpack key
    rw [o, b, n, m, d]
    cases u <;> rfl
  · rfl

end IsaWitness.Release.KeyedSys
