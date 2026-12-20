/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.DescInv
public import IsaWitness.ModelIface.Arch.Interface.OriginsSupply
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.SideSyncTranslate
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.TranslateUncls

@[expose] public noncomputable section
/-!
# D2731: `Side`-transported `AArch64_TranslateAddress` event-origin theorem

Combines:
* `translateAddress_unclsOrGIC` (511-function cone): every read/write logged by
  `AArch64_TranslateAddress` is either unclassified under `armCls` or targets `GIC_BASE`;
* `TranslateEquivV2` + `InScope.descMem`: no walk read/write targets `GIC_BASE`, so every read is
  unclassified (`UnclassifiedReads`) and no event is classified (`ClsTouchesEl0` holds vacuously);
* `translateAddress_sideSync` (513-function cone): under `Side armCls u.mem m_ref`, the hardware
  run on `u` matches the shadow trace run on `{u with mem := m_ref}` identically, yielding exact
  `ad`, `RegsAfter`, `applyUpdate`, `ClsTouchesEl0`, and `TTWWritesInWalk`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

private theorem reads_eq_aligned_true (c : Cfg) (m : PhysMem) (acc : AccessDescriptor)
    (aligned : Bool) (va : BitVec 64) :
    (translate c m (accessOf acc aligned) va).reads =
    (translate c m (accessOf acc true) va).reads := by
  unfold translate
  have hvo : c.vaOutOfRange (accessOf acc aligned) va = c.vaOutOfRange (accessOf acc true) va := by
    unfold Cfg.vaOutOfRange Cfg.addrTop accessOf; rfl
  rw [hvo]
  split
  · rfl
  · generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w
    rcases w with ⟨reads, res⟩
    cases res <;> rfl

private theorem reads_eq_of_update {c : Cfg} {m : PhysMem} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} {alt : Alt} {u : LeafUpdate}
    (halt : alt ∈ (translate c m (accessOf acc aligned) va).alts)
    (hu : alt.update = some u) :
    u.addr ∈ (translate c m (accessOf acc true) va).reads := by
  have hne : (c.epd || c.vaOutOfRange (accessOf acc aligned) va || c.e0pd) = false := by
    unfold translate at halt
    split at halt
    · simp only [List.mem_singleton] at halt; rw [halt] at hu; cases hu
    · rename_i hcond; exact Bool.eq_false_iff.mpr hcond
  have hne' : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
    simpa [accessOf, Cfg.vaOutOfRange, Cfg.addrTop] using hne
  have hne0 : (c.epd || c.vaOutOfRange ⟨false, true, false, true⟩ va || c.e0pd) = false := by
    have h0 := Bool.or_eq_false_iff.mp hne'
    have h00 := Bool.or_eq_false_iff.mp h0.1
    simp [h00.1, h0.2, vaOutOfRange_data_of_any c (accessOf acc true) va h00.2]
  have hreq : (translate c m (accessOf acc true) va).reads =
      (translate c m ⟨false, true, false, true⟩ va).reads := by
    unfold translate
    simp only [hne', hne0, Bool.false_eq_true, ↓reduceIte]
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w
    rcases w with ⟨reads, res⟩
    cases res <;> rfl
  rw [hreq]
  exact update_addr_mem_reads c m (accessOf acc aligned) va halt hu

/-- In an in-scope state `u'`, `AArch64_TranslateAddress` succeeds and every `.memRead` or
`.memWrite` it logs is unclassified under `armCls` (neither classified nor targeting `GIC_BASE`). -/
private theorem memAccesses_memWrite_mem {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag ∈ es) :
    (true, pa, n) ∈ memAccesses es := by
  unfold memAccesses
  rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag, he, rfl⟩

/-- Under `TranslateEquivV2`, every `.memWrite` event logged by `AArch64_TranslateAddress` in an
in-scope EL0 state writes only `IsWalkByte s` bytes. -/
theorem translate_memWrite_in_walkByteV2 (hTE : SupplyTranslateEquiv)
    {s s' : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {c : Cfg} {ad : AddressDescriptor}
    (hscope : SupplyScopeV2 s va acc c)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad s')
    {pa n : Nat} {va' : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈
      newEvents s (AArch64_TranslateAddress va acc aligned size s))
    {a : Nat} (hlo : pa ≤ a) (hhi : a < pa + n) : IsWalkByte s a := by
  obtain ⟨ad0, s0, hrun0, alt, halt, _, _, _, evs, hevs, hacc, _, _, _⟩ :=
    hTE s va acc aligned size c hscope.1 hscope.2.1 hscope.2.2
  rw [hrun] at hrun0
  cases hrun0
  have he' : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈ evs := by
    have hnd : newEvents s (AArch64_TranslateAddress va acc aligned size s) = evs := by
      rw [hrun]; exact newEvents_of hevs
    rwa [hnd] at he
  have hm : (true, pa, n) ∈
      accessesOf (translate c (memOf s) (accessOf acc aligned) va) alt.update := by
    rw [← hacc]
    exact memAccesses_memWrite_mem he'
  unfold accessesOf at hm
  rw [List.mem_append, List.mem_map] at hm
  rcases hm with ⟨_, _, hfalse⟩ | hupd
  · simp at hfalse
  · cases hu : alt.update with
    | none => rw [hu] at hupd; simp at hupd
    | some u =>
      rw [hu] at hupd
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
      rcases hupd with ⟨hfalse, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hfalse
      · exact isWalkByte_of_leafUpdate hscope.1.cfg halt hu hlo hhi


theorem translateAddress_inScope_uncls (hTE : SupplyTranslateEquiv)
    {u' : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int} {c : Cfg}
    (hscope : SupplyScopeV2 u' va acc c) :
    ∃ ad t',
      AArch64_TranslateAddress va acc aligned size u' = .ok ad t' ∧
      UnclassifiedReads (newEvents u' (AArch64_TranslateAddress va acc aligned size u')) ∧
      (∀ e ∈ newEvents u' (AArch64_TranslateAddress va acc aligned size u'),
        ∀ a, ¬ Touches armCls e a) ∧
      TTWWritesInWalk u' (newEvents u' (AArch64_TranslateAddress va acc aligned size u')) := by
  obtain ⟨ad, t', hrun, alt, halt, _, _, _, evs, hevs, hacc, _, _, _⟩ :=
    hTE u' va acc aligned size c hscope.1 hscope.2.1 hscope.2.2
  have hnd : newEvents u' (AArch64_TranslateAddress va acc aligned size u') = evs := by
    rw [hrun]; exact newEvents_of hevs
  have hug := (translateAddress_unclsOrGIC va acc aligned size).newEvents_ok u'
  have hnoGIC_read : ∀ pa n va' kd tag,
      Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈
        newEvents u' (AArch64_TranslateAddress va acc aligned size u') →
      pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd tag he
    have he' : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈ evs := by
      rwa [hnd] at he
    have hm : (false, pa, n) ∈
        accessesOf (translate c (memOf u') (accessOf acc aligned) va) alt.update := by
      rw [← hacc]; unfold memAccesses; rw [List.mem_filterMap]
      exact ⟨_, he', rfl⟩
    unfold accessesOf at hm
    rw [List.mem_append, List.mem_map] at hm
    have hpa : pa ∈ (translate c (memOf u') (accessOf acc true) va).reads := by
      rcases hm with ⟨d, hd, hpair⟩ | hupd
      · simp only [Prod.mk.injEq] at hpair
        rw [← reads_eq_aligned_true c (memOf u') acc aligned va]
        exact hpair.2.1 ▸ hd
      · cases hu : alt.update with
        | none => rw [hu] at hupd; simp at hupd
        | some u =>
          rw [hu] at hupd
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
          rcases hupd with ⟨_, rfl, _⟩ | ⟨hf, _, _⟩
          · exact reads_eq_of_update halt hu
          · cases hf
    exact (hscope.1.descMem pa hpa 0 (by decide)).2.1
  have hnoGIC_write : ∀ pa n va' kd v tag,
      Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈
        newEvents u' (AArch64_TranslateAddress va acc aligned size u') →
      pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd v tag he
    have he' : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈ evs := by
      rwa [hnd] at he
    have hm : (true, pa, n) ∈
        accessesOf (translate c (memOf u') (accessOf acc aligned) va) alt.update := by
      rw [← hacc]; unfold memAccesses; rw [List.mem_filterMap]
      exact ⟨_, he', rfl⟩
    unfold accessesOf at hm
    rw [List.mem_append, List.mem_map] at hm
    rcases hm with ⟨_, _, hf⟩ | hupd
    · simp at hf
    · cases hu : alt.update with
      | none => rw [hu] at hupd; simp at hupd
      | some u =>
        rw [hu] at hupd
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
        rcases hupd with ⟨hf, _, _⟩ | ⟨_, rfl, _⟩
        · cases hf
        · exact (hscope.1.descMem u.addr (reads_eq_of_update halt hu) 0 (by decide)).2.1
  refine ⟨ad, t', hrun, ?_, ?_, ?_⟩
  · intro pa n va' kd tag he
    have h1 := hug _ he
    have hng := hnoGIC_read pa n va' kd tag he
    simp [unclsOrGICb, hng] at h1
    simp [h1]
  · intro e he a ht
    cases e with
    | memRead pa n va' kd tag =>
      have h1 := hug _ he
      have hng := hnoGIC_read pa n va' kd tag he
      simp [unclsOrGICb, hng] at h1
      simp [Touches, h1] at ht
    | memWrite pa n va' kd v tag =>
      have h1 := hug _ he
      have hng := hnoGIC_write pa n va' kd v tag he
      simp [unclsOrGICb, hng] at h1
      simp [Touches, h1] at ht
    | _ => simp [Touches] at ht
  · intro e he
    cases e with
    | memWrite pa n va' kd v tag =>
      cases kd with
      | AK_ttw _ =>
        cases v with
        | none => trivial
        | some val =>
          intro a hlo hhi
          exact translate_memWrite_in_walkByteV2 hTE hscope hrun he hlo hhi
      | _ => trivial
    | _ => trivial

/-- Master `Side`-transported `AArch64_TranslateAddress` theorem: given `InScope` at shadow trace
memory `m_ref` and `Side armCls u.mem m_ref` on the hardware run `u`, the hardware run agrees
identically with the shadow run on `ad`, `newEvents`, and `regs`, emits zero classified events,
and every valued `.AK_ttw` write targets `IsWalkByte {u with mem := m_ref}`. -/
theorem translateAddress_side_origins (hTE : SupplyTranslateEquiv)
    {s u : State} {m_ref : Mem} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {c : Cfg}
    (hscope : SupplyScopeV2 {u with mem := m_ref} va acc c)
    (hside : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc aligned size u))) :
    ∃ (ad : AddressDescriptor) (t_ref : State) (alt : Alt),
      AArch64_TranslateAddress va acc aligned size {u with mem := m_ref} = .ok ad t_ref ∧
      AArch64_TranslateAddress va acc aligned size u =
        withMem (replayWrites
          (newEvents {u with mem := m_ref}
            (AArch64_TranslateAddress va acc aligned size {u with mem := m_ref})) u.mem)
          (.ok ad t_ref) ∧
      newEvents u (AArch64_TranslateAddress va acc aligned size u) =
        newEvents {u with mem := m_ref}
          (AArch64_TranslateAddress va acc aligned size {u with mem := m_ref}) ∧
      t_ref.mem = replayWrites
        (newEvents u (AArch64_TranslateAddress va acc aligned size u)) m_ref ∧
      alt ∈ (translate c (memOf {u with mem := m_ref}) (accessOf acc aligned) va).alts ∧
      Agrees {u with mem := m_ref} va acc c alt.outcome ad ∧
      RegsAfter acc (translate c (memOf {u with mem := m_ref}) (accessOf acc aligned) va)
        {u with mem := m_ref} t_ref ∧
      t_ref.mem = applyUpdate c.ee m_ref alt.update ∧
      ClsTouchesEl0 s (newEvents u (AArch64_TranslateAddress va acc aligned size u)) ∧
      TTWWritesInWalk {u with mem := m_ref}
        (newEvents u (AArch64_TranslateAddress va acc aligned size u)) := by
  obtain ⟨ad, t_ref, hrun_ref, huncls, hnocls, httw⟩ := translateAddress_inScope_uncls hTE hscope
  let u_ref : State := {u with mem := m_ref}
  have hss := (translateAddress_sideSync va acc aligned size).2 u_ref u.mem
  have hu_eq : ({u_ref with mem := u.mem} : State) = u := by cases u; rfl
  rw [hu_eq] at hss
  have hsync0 := hss hside huncls
  have hsync : AArch64_TranslateAddress va acc aligned size u =
      withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) u.mem)
        (.ok ad t_ref) := by
    calc AArch64_TranslateAddress va acc aligned size u
        = withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) u.mem)
            (AArch64_TranslateAddress va acc aligned size u_ref) := hsync0
      _ = _ := by rw [hrun_ref]
  have hnev_eq : newEvents u (AArch64_TranslateAddress va acc aligned size u) =
      newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) := by
    simp [newEvents, finSt, withMem, hsync, hrun_ref, u_ref]
  obtain ⟨ad0, t0, hrun0, alt, halt, hag, hregs, hmem, _, _, _, _, _, _⟩ :=
    hTE u_ref va acc aligned size c hscope.1 hscope.2.1 hscope.2.2
  rw [hrun_ref] at hrun0
  cases hrun0
  obtain ⟨d, hed, hmd⟩ := (translateAddress_sideSync va acc aligned size).1 u_ref
  rw [hrun_ref] at hed hmd
  dsimp only [finSt] at hed hmd
  have hnd : newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) = d := by
    rw [hrun_ref]; exact newEvents_of hed
  refine ⟨ad, t_ref, alt, hrun_ref, hsync, hnev_eq, ?_, halt, hag, hregs, hmem, ?_, ?_⟩
  · rw [hnev_eq, hnd]; exact hmd
  · intro e he a ht
    rw [hnev_eq] at he
    exact absurd ht (hnocls e he a)
  · rw [hnev_eq]; exact httw

end IsaWitness.Std.MemModel.Bridge.WalkDisj
