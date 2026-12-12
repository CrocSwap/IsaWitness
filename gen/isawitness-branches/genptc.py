# Generate S3PartTakenCensus.lean: census fields 1-3 as CensusFpOK (S3CensusFp), W' := census footprint,
# prog_runOK_execInvTS_sets; the rest of `s3_partTaken_of_gaps` copied verbatim (every substitution asserted).
import sys
# usage: genptc.py S3PARTTAKEN_IN OUT_DIR
src = open(sys.argv[1]).read(); P = sys.argv[2] + '/'
lines = src.split('\n')
imports = [l for l in lines[:80] if l.startswith(('public import', 'import'))]
opens = '\n'.join(l for l in lines[:150] if l.startswith('open '))
a = src.index('theorem s3_partTaken_of_gaps {Q')
b = src.index('/-! ## Non-vacuous satisfiability witness -/')
thm = src[a:b].rstrip()

def sub(s, old, new):
    assert s.count(old) == 1, ('substitution', old[:70], s.count(old))
    return s.replace(old, new)

thm = sub(thm, 'theorem s3_partTaken_of_gaps {Q', 'theorem s3_partTaken_of_gaps2 {Q')
thm = sub(thm, 'S3Hyp inv s c acc → PartTakenInventoryCensus Q inv)', 'S3Hyp inv s c acc → PartTakenInventoryCensus2 Q inv)')
thm = sub(thm, 'obtain ⟨hWritesSub, hWriteFpOK, hWriteDisj, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩ :=',
          'obtain ⟨⟨hSets, _, hDedup, hWriteDisj, hNodup⟩, hViewQuiet, hRaisesAllowed, hCallArgs, hLs64Calls⟩ :=')
thm = sub(thm, "let W' : Footprint := execWritesFp (d.witness.effects.writes ++ callWrites d.witness.effects.calls)\n",
          "let W' : Footprint := execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)\n"
          "  have hWriteDisj : W'.Pairwise Exception.Disj := hWriteDisj\n"
          "  have hWriteFpOK : WriteFpOK W' := ⟨hDedup, hWriteDisj, hNodup⟩\n")
thm = sub(thm, "prog_runOK_execInvTS (Term := PartTakenTerm) sX W' hWriteDisj\n"
               "      (fun _ hl => mem_execWritesFp_of_mem (List.mem_append_left _ hl))\n"
               "      (fun l hl => hWritesSub l (List.mem_append_left _ hl))\n",
          "prog_runOK_execInvTS_sets (Term := PartTakenTerm) sX W' hWriteDisj\n")
thm = sub(thm, "(d.witness.effects.writes_ok cs hcs real d.fields)\n", "(hSets real cs hcs d.fields)\n")

# Decision (R) (ct-1 ask, boss to confirm): drawsSafe binder guarded by S3Hyp, like census.
if "S3Hyp inv s c acc \u2192 \u2200 (f : Form)" not in thm:
  thm = sub(thm, "    (drawsSafe : \u2200 (inv : InventoryWitnesses) (f : Form) (w : FormWitness f), inv f = some w \u2192\n",
          "    (drawsSafe : \u2200 (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg)\n"
          "      (acc : AccessDescriptor), S3Hyp inv s c acc \u2192 \u2200 (f : Form) (w : FormWitness f), inv f = some w \u2192\n")
if "(drawsSafe inv s c acc H " not in thm:
  thm = sub(thm, "(drawsSafe inv d.form d.witness hInv ", "(drawsSafe inv s c acc H d.form d.witness hInv ")
# Decision (A): the receipt footprint is the census footprint = takenWrites.
thm = sub(thm, "  exact \u27e8t, cls, hout, hsync, hedscr\u27e9",
          "  -- decision 112: the census footprint drops census writes that are call writes; widen back by monotonicity\n"
          "  refine \u27e8t, cls, exceptionOutcomeTaken_mono (fun x hx => ?_) hout, hsync, hedscr\u27e9\n"
          "  rw [\u2190 censusWrites_eq_taken]\n"
          "  simp only [List.mem_append, censusWritesNC, List.mem_filter] at hx \u22a2\n"
          "  rcases hx with (\u27e8h, -\u27e9 | h) | h\n"
          "  \u00b7 exact Or.inl (Or.inl h)\n"
          "  \u00b7 exact Or.inl (Or.inr h)\n"
          "  \u00b7 exact Or.inr h")

# l6-2 batch 2: s3_partTaken_of_gaps concludes PartTakenDecl (declared footprint); gaps2 concludes PartTaken.
if "    PartTakenDecl := by" in thm:
  thm = sub(thm, "    PartTakenDecl := by", "    PartTaken := by")
# GapFp (F): the census footprint's form writes lie in Cycle.takenLocs (filter membership).
if "have hFp : GapFp W'" in thm:
  thm = sub(thm, "  have hFp : GapFp W' := \u27e8_, _, rfl, fun l hl => List.mem_append_left _ (hWritesSub l (List.mem_append_left _ hl))\u27e9",
          "  have hFp : GapFp W' := \u27e8_, _, rfl, fun l hl => by\n"
          "    simp only [censusWrites, List.mem_filter, decide_eq_true_eq] at hl\n"
          "    rw [\u2190 censusLocs_eq_taken]; exact hl.2\u27e9")

defs = '''/-- **Per-witness census (fields 1–3 reshaped)**: `CensusFpOK` (census register updates into the census footprint,
call writes are data, the footprint is entry-compatible in the deduplicated sense, pairwise disjoint, duplicate-free),
then `PartTakenCensusOK`'s fields 4–7 unchanged. -/
@[expose] def PartTakenCensusOK2 (Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop)
    {f : Form} (w : FormWitness f) : Prop :=
  CensusFpOK w ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
      (cs.prog real fields).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
      (cs.prog real fields).Raises [.undefined, .see, .exceptionTaken, .unpredictable]) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real]
    (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields,
      (cs.prog real fields).CallArgs Q (fun _ => True)) ∧
  (∀ k, k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind) →
    k ∈ w.effects.calls → f ∈ ls64Forms)

/-- Inventory-wide census obligations (`PartTakenCensusOK2`). -/
@[expose] def PartTakenInventoryCensus2 (Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop)
    (inv : InventoryWitnesses) : Prop :=
  ∀ f (w : FormWitness f), inv f = some w → PartTakenCensusOK2 Q w

/-- `s3_partTaken_of_gaps` with the reshaped census (`PartTakenInventoryCensus2`): the write footprint is the census
footprint `execWritesFp (censusWrites w ++ callWrites w.effects.calls)`, register updates are census updates
(`prog_runOK_execInvTS_sets`), and `WriteFpOK` comes from `CensusFpOK`. `drawsSafe` is guarded by `S3Hyp`
(like `census`); every other gap hypothesis is unchanged. -/
'''
out = ["module"] + imports + ["public import IsaWitness.Std.Cycle.Proof.S3PartTaken", "public import IsaWitness.Std.Cycle.Proof.S3CensusFp",
                              'import all IsaWitness.Std.Cycle.Proof.S3PartTaken',
                              'import all IsaWitness.Std.Cycle.Proof.S3CensusFp',
                              'import IsaWitness.Std.Cycle.Proof.S3PartTakenBridge', '',
       '/-! # S3 Part (d) with the reshaped census (fields 1–3 = `CensusFpOK`; generated by genptc.py from `S3PartTaken`) -/',
       '', opens, '', 'namespace IsaWitness.Std.Cycle.Proof', 'set_option autoImplicit false', '', 'public section', '',
       defs + thm, '', 'end', '', 'end IsaWitness.Std.Cycle.Proof', '']
open(P + 'S3PartTakenCensus.lean', 'w').write('\n'.join(out))
print('ok', len(thm.split('\n')))
