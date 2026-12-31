/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelSveWrong

@[expose] public section
namespace IsaWitness.Std.MemModel.Sve
open Cat
set_option autoImplicit false

def streamNeon : Kind := .AK_arch (.SAcc_ASIMD true)

/-- HBBTV exempts the streaming vector read in StreamNeon. -/
theorem stream_allowed : allowed (rr streamNeon plain) = true := by decide

-- The old classifier discarded streaming mode on an ASIMD read.
def ignoreStreaming : Kind → Kind
  | .AK_arch (.SAcc_ASIMD _) => asimd
  | k => k

/-- Ignoring streaming mode wrongly forbids StreamNeon. -/
theorem streaming_wrong :
    allowed (rr (ignoreStreaming streamNeon) plain) = false ∧
    allowed (rr streamNeon plain) = true := ⟨asimd_plain, stream_allowed⟩

abbrev Edges := List (Nat × Nat)

def reg (w : Bool) (num i : Nat) (addr : Bool := false) : Event :=
  {kind := if w then .regWrite else .regRead, isAddrSrc := addr,
   tid := some 0, reg := some num, instId := i}

def candidate (es : List Event) (rf co data : Edges) : FinExec es.length :=
  let ev := fun (i : Fin es.length) => es[i]
  { ev, po := BRel.ofFn fun i j =>
      (ev i).tid.isSome && (ev i).tid == (ev j).tid && (ev i).instId < (ev j).instId
    rf := pairs rf, co := pairs co, rmw := brEmpty, amo := brEmpty, lxsx := brEmpty
    sm := BRel.ofFn fun i j => i == j && (ev i).isM
    iicoData := pairs data, iicoCtrl := brEmpty, iicoOrder := brEmpty }

-- Vector lane to X3, EOR to X4, then X4 as an address input.
def addrVector (last : Kind) : FinExec 10 :=
  candidate [iw, put 1, load sve 0 1, reg true 32 0, reg false 32 1, reg true 3 1,
    reg false 3 2, reg true 4 2, reg false 4 3 true, load last 3 0]
    [(1,2),(0,9)] [(0,1)] [(2,3),(4,5),(6,7),(8,9)]

private abbrev ss := (addrVector sve).toCandidateExec
private abbrev v := Variant.el0Default

private theorem grows {i j : Fin 10} (h : ss.po i j) :
    (ss.ev i).instId < (ss.ev j).instId := by
  change (_ && decide ((ss.ev i).instId < (ss.ev j).instId)) = true at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

private theorem transfer (i j : Fin 10) (w : ss.Wreg i) (r : ss.Rreg j)
    (po : ss.po i j) (g : ss.sameGpr i j) (next : (ss.ev i).instId + 1 = (ss.ev j).instId) :
    dtrmStep v ss i j := by
  refine .inl (.inl ⟨i, ⟨rfl, ?_⟩, j, ⟨i, ⟨rfl,w⟩, ⟨po,g⟩, ?_⟩, rfl,r⟩)
  · rintro ⟨_,h⟩
    exact Bool.noConfusion h
  · rintro ⟨k, ⟨l, ⟨a,_⟩, eq,_⟩, b,_⟩
    subst l
    have lo := grows a
    have hi := grows b
    apply Nat.not_le_of_gt hi
    rw [← next]
    exact lo

private theorem raw : addrDep v ss 2 9 := by
  have d : dtrm v ss 2 8 := by
    have a := transfer 3 4 rfl rfl rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
    have b := transfer 5 6 rfl rfl rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
    have c := transfer 7 8 rfl rfl rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
    have x : dtrmStep v ss 2 3 := .inr (.single rfl)
    have y : dtrmStep v ss 4 5 := .inr (.single rfl)
    have z : dtrmStep v ss 6 7 := .inr (.single rfl)
    exact .tail (.tail (.tail (.tail (.tail (.single x) a) y) b) z) c
  exact ⟨9, ⟨8, ⟨8, ⟨2, ⟨rfl,rfl,rfl⟩, d,rfl⟩, rfl,rfl⟩,
    .single rfl, 8, ⟨rfl,rfl⟩, .single rfl⟩, rfl, .inl (.inl ⟨rfl,rfl⟩)⟩

-- A wrong model adds unfiltered address dependencies to the order.
def unfiltered {E : Type} (x : CandidateExec E) : Rel E :=
  rPlus (rUnion (Cat.ob Variant.el0Default x) (addrDep Variant.el0Default x))

/-- The extra address edge closes a cycle in AddrSS even though the second read is marked. -/
theorem address_wrong :
    ¬ Irreflexive (unfiltered (addrVector sve).toCandidateExec) ∧
    ¬ orderedAddrDep Variant.el0Default (addrVector sve).toCandidateExec 2 9 := by
  have a : obs ss 1 2 := .inl ⟨2, .inl ⟨2, ⟨1, ⟨rfl,rfl,rfl⟩, rfl,
    fun h => Nat.noConfusion (Option.some.inj h.2)⟩, rfl,rfl,rfl⟩, .inr rfl⟩
  have b : obs ss 9 1 := .inl ⟨1, .inr ⟨1, ⟨9, ⟨rfl,rfl,rfl⟩, .inl ⟨0,rfl,rfl⟩,
    fun h => Nat.noConfusion (Option.some.inj h.2)⟩, rfl,rfl,rfl⟩, .inr rfl⟩
  constructor
  · intro h
    exact h 1 (.tail (.tail (.single (.inl (.single (.inr a)))) (.inr raw))
      (.inl (.single (.inr b))))
  · rintro ⟨j,⟨_,h⟩,rfl,_⟩
    exact h ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

end IsaWitness.Std.MemModel.Sve
