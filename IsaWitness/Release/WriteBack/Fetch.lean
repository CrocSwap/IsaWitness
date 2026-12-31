/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Computed
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRead
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Bridge Bridge.Thread
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)
set_option autoImplicit false
abbrev Log := List Sail.ConcurrencyInterfaceV1.Event

theorem read4_agree {m n : Mem} {pa : Nat}
    (h : ∀ i, i < 4 → m.get? (pa + i) = n.get? (pa + i)) :
    read4 m pa = read4 n pa := by
  simp only [Std.ExtHashMap.get?_eq_getElem?] at h
  unfold read4
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [h0,h 1 (by decide),h 2 (by decide),h 3 (by decide)]

/-- Fetch observations agree after every prefix, including logged memory updates. -/
theorem fetches_side {es : Log} {m n : Mem} (h : Side armCls m n es) :
    fetches es m = fetches es n := by
  induction es generalizing m n with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first,rest⟩ := h
    simp only [fetches,ih rest]
    cases e <;> try rfl
    case memRead pa len va kd tag =>
      cases kd <;> try rfl
      case AK_ifetch =>
        by_cases l : len = 4
        · subst len
          simp only [ite_true,List.cons.injEq,and_true]
          exact read4_agree first
        · simp [l]

/-- The cycle result equals the unique word replayed from the actual run memory and log.
Both sides give none on missing bytes, wrong width, absent or ambiguous fetch. -/
theorem fetched_hwISA {α : Type} {p : M α} {x : HwTrace} {s : St} {m : Mem}
    (h : HwISA p x s m) :
    fetched x = match fetches (newEvents {s with mem := m} (p {s with mem := m})) m with
      | [word] => word
      | _ => none := by
  rw [h.1,fetches_side h.2.2]
  rfl

theorem fetches_append (pre post : Log) (m : Mem) :
    fetches (pre ++ post) m = fetches pre m ++ fetches post (replayWrites pre m) := by
  induction pre generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append,fetches,ih,replayWrites,List.foldl_cons]
    cases e <;> try rfl
    case memRead _ _ _ kd _ => cases kd <;> rfl

def NoFetch (es : Log) := ∀ m, fetches es m = []

/-- With one four-byte fetch, use exactly the writes before it in the run from m. -/
theorem fetched_prefix {α : Type} {p : M α} {x : HwTrace} {s : St} {m : Mem}
    (h : HwISA p x s m) {pre post : Log} {pa : Nat} {va : Option Nat} {tag : Bool}
    (log : newEvents {s with mem := m} (p {s with mem := m}) =
      pre ++ .memRead pa 4 va (.AK_ifetch ()) tag :: post)
    (before : NoFetch pre) (after : NoFetch post) :
    fetched x = read4 (replayWrites pre m) pa := by
  rw [fetched_hwISA h,log,fetches_append,before]
  simp [fetches,after _]

theorem assemble (v : BitVec 32) :
    (v.extractLsb' 0 8).toNat + 256 * (v.extractLsb' 8 8).toNat +
      65536 * (v.extractLsb' 16 8).toNat + 16777216 * (v.extractLsb' 24 8).toNat = v.toNat := by
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem read4_of_bytes {m : Mem} {pa : Nat} {v : BitVec 32}
    (h : ∀ i, i < 4 → m.get? (pa + i) = some (v.extractLsb' (8 * i) 8)) :
    read4 m pa = some v.toNat := by
  simp only [Std.ExtHashMap.get?_eq_getElem?] at h
  unfold read4
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [h0,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  exact congrArg some (assemble v)

private theorem byte_ok {s : St} {pa : Nat} {b : BitVec 8} (h : s.mem[pa]? = some b) :
    (PreSail.readByte (ue := ArmFull.exception) pa : M _) s = .ok b s := by
  simp only [PreSail.readByte,bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,
    Std.ExtHashMap.get?_eq_getElem?,h]
  rfl

/-- The four-byte lookup succeeds exactly when Sail's byte reader returns that word. -/
theorem read4_iff (s : St) (pa w : Nat) : read4 s.mem pa = some w ↔
    ∃ v, (PreSail.readBytes (ue := ArmFull.exception) 4 pa : M _) s = .ok v s ∧
      v.1.toNat = w := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,c,hc,d,hd,_⟩ :
        ∃ a, s.mem[pa]? = some a ∧ ∃ b, s.mem[pa + 1]? = some b ∧
          ∃ c, s.mem[pa + 2]? = some c ∧ ∃ d, s.mem[pa + 3]? = some d ∧
            a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat = w := by
      simpa only [read4,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] using h
    obtain ⟨⟨_,_⟩,one⟩ : ∃ v, (PreSail.readBytes (ue := ArmFull.exception) 1 (pa+3) : M _) s =
        .ok v s := by
      rw [PreSail.readBytes.eq_2,bind_ok (byte_ok hd)]
      exact ⟨_,rfl⟩
    obtain ⟨⟨_,_⟩,two⟩ : ∃ v, (PreSail.readBytes (ue := ArmFull.exception) 2 (pa+2) : M _) s =
        .ok v s := by
      rw [PreSail.readBytes.eq_3 (pa+2) 1 (by decide),bind_ok (byte_ok hc),show pa + 2 + 1 = pa + 3 from rfl,bind_ok one]
      exact ⟨_,rfl⟩
    obtain ⟨⟨_,_⟩,three⟩ : ∃ v, (PreSail.readBytes (ue := ArmFull.exception) 3 (pa+1) : M _) s =
        .ok v s := by
      rw [PreSail.readBytes.eq_3 (pa+1) 2 (by decide),bind_ok (byte_ok hb),show pa + 1 + 1 = pa + 2 from rfl,bind_ok two]
      exact ⟨_,rfl⟩
    have ok : ∃ v, (PreSail.readBytes (ue := ArmFull.exception) 4 pa : M _) s = .ok v s := by
      rw [PreSail.readBytes.eq_3 pa 3 (by decide),bind_ok (byte_ok ha),bind_ok three]
      exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := ok
    exact ⟨v,hv,Option.some.inj ((read4_of_bytes (readBytes_ok 4 pa s s v hv).2).symm.trans h)⟩
  · rintro ⟨v,hv,rfl⟩
    exact read4_of_bytes (readBytes_ok 4 pa s s v hv).2

/-- With a unique four-byte fetch, a mark can decode exactly the word returned by Sail
at the replayed prefix of the HwISA run. Missing bytes give no word. -/
theorem fetched_sail_iff {α : Type} {p : M α} {x : HwTrace} {s : St} {m : Mem}
    (h : HwISA p x s m) {pre post : Log} {pa : Nat} {va : Option Nat} {tag : Bool}
    (log : newEvents {s with mem := m} (p {s with mem := m}) =
      pre ++ .memRead pa 4 va (.AK_ifetch ()) tag :: post)
    (before : NoFetch pre) (after : NoFetch post) (w : Nat) :
    let t := {s with mem := replayWrites pre m}
    fetched x = some w ↔
      ∃ v, (PreSail.readBytes (ue := ArmFull.exception) 4 pa : M _) t = .ok v t ∧
        v.1.toNat = w := by
  rw [fetched_prefix h log before after]
  exact read4_iff {s with mem := replayWrites pre m} pa w

open ArmFull ArmFull.Functions

private theorem sail_word {vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request 4 vasize (BitVec pa_size) ts Arch.arch_ak) (s t : St)
    (v : BitVec (8 * 4) × Option Bool)
    (h : (PreSail.sail_mem_read req : M _) s = .ok (.Ok v) t) :
    read4 s.mem req.pa.toNat = some v.1.toNat := by
  let e : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat 4 (req.va.map (·.toNat)) req.access_kind req.tag
  let s1 := {s with events := s.events.push e}
  have log : (PreSail.logEvent e : M Unit) s = .ok () s1 := rfl
  have unf : (PreSail.sail_mem_read req : M _) s =
      ((PreSail.logEvent e : M Unit) >>= fun _ =>
        (PreSail.readBytes (ue := ArmFull.exception) 4 req.pa.toNat : M _) >>=
          fun w => pure (.Ok w)) s := rfl
  rw [unf,bind_ok log] at h
  rcases PreSail.readBytes_state (ue := ArmFull.exception) 4 req.pa.toNat s1 with
    ⟨w,hw⟩|⟨err,he⟩
  · rw [bind_ok hw] at h
    injection h with eq _
    injection eq with vw
    rw [← vw]
    exact read4_of_bytes (readBytes_ok 4 req.pa.toNat s1 s1 w hw).2
  · rw [bind_err he] at h; cases h

/-- In a cycle split around its one successful Sail instruction read, the decoded
word is exactly the value passed to the continuation. The prefix must replay its writes. -/
theorem fetched_sail {α β : Type} {vasize pa_size : Nat} {ts : Type}
    {x : HwTrace} {s : St} {m : Mem} (q : M α)
    (req : α → Mem_read_request 4 vasize (BitVec pa_size) ts Arch.arch_ak)
    (k : α → Result (BitVec (8 * 4) × Option Bool) Arch.abort → M β)
    (h : HwISA (q >>= fun a => PreSail.sail_mem_read (req a) >>= k a) x s m)
    (hq : MemReify q) {a : α} {t u : St} {v : BitVec (8 * 4) × Option Bool}
    (pre : q {s with mem := m} = .ok a t)
    (kind : (req a).access_kind = .AK_ifetch ())
    (read : (PreSail.sail_mem_read (req a) : M _) t = .ok (.Ok v) u)
    (hk : MemReify (k a (.Ok v)))
    (before : NoFetch (newEvents {s with mem := m} (q {s with mem := m})))
    (after : NoFetch (newEvents u (k a (.Ok v) u))) :
    fetched x = some v.1.toNat := by
  let start := {s with mem := m}
  obtain ⟨d,hd,hm⟩ := hq start
  obtain ⟨e,he,_⟩ := hk u
  rw [newEvents_of hd] at before
  rw [newEvents_of he] at after
  have pre' : q start = .ok a t := pre
  rw [pre'] at hd hm
  have ev := (sail_mem_read_ok (req a) t u (.Ok v) read).1
  rw [kind] at ev
  have split : newEvents start ((q >>= fun a => PreSail.sail_mem_read (req a) >>= k a) start) =
      d ++ .memRead (req a).pa.toNat 4 ((req a).va.map (·.toNat)) (.AK_ifetch ()) (req a).tag :: e := by
    rw [bind_ok pre',bind_ok read]
    apply newEvents_of
    change t.events.toList = _ at hd
    rw [he,ev,Array.toList_push,hd]
    simp [List.append_assoc]
  rw [fetched_prefix h split before after]
  change t.mem = replayWrites d m at hm
  rw [← hm]
  exact sail_word _ _ _ _ read

end IsaWitness.Release.WriteBack
