D2473(3) DESIGN NOTE (rule 7): tag-aware memory frame for the callee summaries. Owner concurrency-5e08; draft 1, 2026-12-18 ~08:50Z.
For reviewer-2 review tonight. I build on a branch; landing waits for Doug (Export/KitMem and CalleeSummary.Defs interface change).

PROBLEM (kernel-checked by linecert-fam)
- KitMem.WriteNoAlias A1 says: every low x (bit 55 = 0) with the same PA as a footprint byte is in InFoot (exact VAs).
- Under TBI0 = 1 the tagged twin x = (va+j) with bits 63:56 ≠ 0 has bit 55 = 0, the same PA, and is not in InFoot.
- So WriteNoAlias, Inv.wna, Pre and Hyp of C1/C2/C3 are unsatisfiable on stock Linux EL0 (TBI0 = 1).
- PlannedWritePost (the store kit's post) carries WriteNoAlias as an antecedent, so every store frame is unusable under TBI.
- Audit D2473(1): no cited claim imports KitMem, KitStoreUMem, HeapAt or CalleeSummary, so the fix touches no citation.

CONVENTION (D2473(4) lesson): VA-level frame and alias clauses compare addresses MODULO THE TBI TAG.
  def untag (x : BitVec 64) : BitVec 64 := x &&& 0x00ff_ffff_ffff_ffff
  def TagEq x y := untag x = untag y
  def TagClosed F x := ∃ y, F y ∧ TagEq x y
- It is config-independent. At TBI0 = 0, a twin with a nonzero top byte is non-canonical, so el0ReadPA?/el0ReadByte? give none. Tag-closing is then harmless: it only drops unreadable addresses from frames.
- At TBI0 = 1 twins share the PA (the model's cfgAt/translate address-top rule), and tag-closing is exactly right.
- No TCR read is needed in any statement.

CHANGES
1. Export/KitMem:
   - InFootT va n x := ∃ j < n, TagEq x (va + ofNat j). It is InFoot tag-closed, and InFoot ⊆ InFootT.
   - WriteNoAliasT: A1 with InFootT. A2 and A3 are unchanged; they are about PAs and descriptors and are tag-free.
     WriteNoAlias → WriteNoAliasT (lemma), so the hypothesis gets WEAKER: trust narrows. At TBI0 = 1 it is satisfiable for private single mappings (the twins are in InFootT).
   - PlannedWritePostT: frame over ¬ InFootT (twins are no longer claimed unchanged, which makes the post honest), plus the readback at the exact va+j as now.
     Optional clause T2 (stage 2): ∀ low x, TagEq x (va+j) → el0ReadByte? t x = none ∨ el0ReadByte? t x = some data_j, which states that twins change. It needs a model lemma "same untag → same PA when both translate". Stage 2 only if the model fact is already exported. Ask the ArchFacts owners.
   - OwnWritesView: unchanged. ownWrites_storeT needs hsub : ∀ x, InFootT va n x → Own x, i.e. Own is tag-closed.
   - The old WriteNoAlias/PlannedWritePost stay (the add-only rule). New names carry a T suffix. Deprecate the old ones after migration.
2. Export/KitStoreUMem.writeCall_post: produce PlannedWritePostT from WriteNoAliasT.
   - The proof is the same: A1T discharges `hnot` with InFootT in place of InFoot, because the frame only needs "x's PA is not a plan PA".
   - The other store kits (KitStoreUGpr/USp, KitStp*, KitStoreFrame, LineCert/LdpStp, KitLoadR) get mechanical T-variants.
3. Export/CalleeSummary/Defs (Doug item):
   - MemFrame C s t := OwnWritesView s t (TagClosed (C.Footprint s)).
   - FootprintWritable stays on the exact Footprint. Writability of twins is not claimed: at TBI0 = 0 they are unmapped.
   - Summary fields are unchanged.
4. TwoRun/CalleeSummary (C1 Push, C2 Alloc, C3 DecRef), mechanical but wide:
   - Inv.wna becomes WriteNoAliasT.
   - Inv.view is restricted to canonical q (untag q = q ∧ bit 55 = 0). The trajectory view (Ent.wr on exact VAs) is exact only there.
   - Add Inv.frame: an OwnWritesView s0 s (TagClosed foot) accumulator. It feeds memFrame directly, rather than deriving memFrame from view as now.
   - Ok.code and the stores/foot facts: all trace addresses are < 2^55 with the top byte zero, so untag = id there and the existing decide/omega proofs go through with a TagEq ↔ Eq lemma for top-byte-zero addresses.
   - Post (PushedX/AllocatedX/Mirrors) is over exact heap VAs. It is unchanged.
5. Lesson D2473(4) for lessons: every VA-level frame or alias clause states its tag convention (exact VA vs modulo-TBI tag). Default: modulo tag, via TagEq/TagClosed.

TRUST AND SPEC
- Hypotheses get weaker (WriteNoAlias → WriteNoAliasT; Inv.view narrower).
- Conclusions: MemFrame drops twins, which were unprovable under TBI anyway and only "true" vacuously. An optional twin clause adds back an honest positive statement.
- No new premise, axiom or opaque. No Sail names (C9). The model fact for T2 only via an exported ArchFacts lemma.

PLAN (pieces of 60 min or less, branch conc/tbi-frame off main 391c12619)
  P1 KitMem T-defs plus WriteNoAlias → T lemma plus ownWrites_storeT.
  P2 writeCall_post T and the store-kit T-variants.
  P3 Defs.MemFrame tag-closed. This breaks the C1/C2/C3 Holds statements, so P3 to P5 go together on the branch.
  P4 Push Inv (wna T, view canonical, frame accumulator).
  P5 Alloc and DecRef, the same changes.
  P6 N-W1 witness: TBI0 = 1 becomes legal, so the witness can be deployment-realistic.

AS BUILT (D2474 rulings (a)(b)(c); branch conc/tbi-frame off main b80e70a3d; supersedes the T-suffix plan above)
- (a) In place, in Export/KitMem: untag, TagEq, TagClosed, TagInterior (tagInterior_le, le_tagClosed), Untagged (x.toNat < 2^55; .of_lt, .low).
  - InFoot is modulo the TBI tag. InFootX is exact. Lemmas: inFoot_of_inFootX, inFoot_at, inFoot_iff_tagClosed, untag_of_lt, tagEq_iff_of_lt, inFoot_iff_inFootX (untagged x, range below 2^56).
  - WriteNoAlias A1 now uses InFoot, so it is weaker. WriteNoAliasX keeps the old exact A1 (D2157 contrast) and implies it: writeNoAlias_of_X.
  - PlannedWritePost and its frame are unchanged in text. Their meaning follows InFoot: tagged twins of written bytes drop out of the frame.
  - KitMemT/KitStoreUMemT (cd2712c25) are retired. The old tip is kept as conc/tbi-frame-t1.
- (b) Untagged as a named scope limit.
  - HeapAt.LowVAs F := ∀ x, F x → Untagged x (was: bit 55 = 0). This is the heap-byte conjunct of the C1/C2/C3 pre and post. Strengthening LowVAs in place, rather than adding a new conjunct: ruled acceptable by reviewer-2; Doug to confirm.
  - RetOk, Ok.spLo/aLo/... already bound every trace VA below 2^55. New lemmas: RetOk.untagged and code_untagged.
  - The C1/C2/C3 Spec module docs gain a "Tag scope (D2473)" paragraph.
- (c) Ent.foot (Push, Alloc, DecRef) is InFootX, so Footprint and FootprintWritable are exact. Defs.MemFrame C s t := OwnWritesView s t (TagClosed (C.Footprint s)).
- Inv (Push, Alloc, DecRef):
  - view is restricted to Untagged q.
  - New field fr: every low q outside the tag closure of each store reads as at entry. memFrame comes from Inv.fr, not from view.
  - Inv.next takes hkeep, the per-step keep: bytes_of_reach for non-memory steps, the load step's read-keep, or the store kit's PlannedWritePost frame.
  - HeapAt.mirrors_store gains hn56 (write range below 2^56). Ent.stores_bound gives it for every store.
- New main modules: TreeInverse.noAlias wraps its exact A1 with inFoot_of_inFootX. Alloc/DecRef ExampleState.inv0 gains fr := rfl, and view := hi.view q hq.low.
- Build: all 329 KitMem-downstream modules (kitmemdown2) compile on the farm. Axioms of Push/Alloc/DecRef.holds, mirrors_store and Example.pre: propext, Classical.choice, Quot.sound.

DOUG-FACING SUMMARY (statement changes for the morning batch)
- PRE NARROWING: HeapAt.LowVAs, the heap-byte conjunct of the C1/C2/C3 PreAt and posts, changes from bit 55 = 0 to toNat < 2^55 (KitMem.Untagged). Caller pointers with a nonzero TBI tag are now out of scope. The polarity audit tracks InFoot only, so this does NOT appear in D2473-PolAudit.post.out. Ruled acceptable by reviewer-2; Doug to confirm.
- HYPOTHESIS WEAKENING: KitMem.WriteNoAlias A1 is modulo the TBI tag. The old exact form is WriteNoAliasX, and writeNoAlias_of_X proves the weakening.
- CONCLUSION NARROWING: Defs.MemFrame is over TagClosed(Footprint): a tagged twin of a written byte may change. Under TBI0=1 it does change, since it is the same PA.
- Unchanged: Footprint and FootprintWritable (exact, InFootX), and the posts' heap content (exact heap VAs).
- Each C1/C2/C3 Spec docstring (PreAt and the posts) carries the tag-scope sentence.
