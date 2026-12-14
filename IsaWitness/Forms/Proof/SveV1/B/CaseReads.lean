module
public import IsaWitness.Forms.Proof.SveV1.B.Reads

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.Std.SveV1.Bytes IsaWitness.ModelIface
open IsaWitness.Forms.Table.SveV1.AccessGate ByteAccessData IsaWitness.Forms.Kit.Reads
set_option autoImplicit false
set_option maxRecDepth 12000

private theorem rejectedReads (b : Bool) :
    (gate b (EodCases.eodW b Cntd.undef)).Reads reads := by
  have sub : ∀ l ∈ BtiStep.btiReads, l ∈ Cntd.reads := list_sub_of_all rfl
  have off := EodCases.eodW_reads (ls := reads) (fun l h => incl l (sub l h)) b
    (k := Cntd.undef) (.raise fun _ _ _ => rfl)
  refine SimdAccess.testRegs_reads (fun r t h => ?_) off off
  unfold Cntd.available
  have agree : ∀ f, featureAt r f = featureAt t f :=
    fun f => FeatureGate.feature_agree f h (incl _ (by decide))
  rw [agree .FEAT_SVE, agree .FEAT_SME]

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

private theorem finish_reads (x : Fields) (vl : Nat) : (finish x vl).Reads reads := by
  unfold finish
  refine .choose fun b => setup_reads (.peek (p_reads _ _) fun mask =>
    .choose fun init => ?_)
  unfold access
  apply descriptor_reads
  intro d
  have body (ptr : BitVec 64) (src : BitVec vl) : (transfer x mask d ptr src).Reads reads :=
    store_reads _ _ _ _ _ _
  exact select_reads _ _ (body b init) (.peek (base_reads x.rn) fun ptr =>
    setup_reads (.peek (z_reads (zt x) vl) (body ptr)))

theorem allReads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 2148 [] (body b x)).Reads reads := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    exact sveBody_reads b _ incl (finish_reads x n)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end St1bBi

namespace St1bBr
open IsaWitness.Std.SveV1.St1bBr

private theorem offset_reads (rm : BitVec 5) :
    ∀ a b, Agree reads a b → offset rm a = offset rm b := by
  intro a b h
  by_cases hz : rm.toNat = 31
  · simp [offset, hz]
  · simpa [offset, base, hz] using base_reads rm a b h

private theorem finish_reads (x : Fields) (vl : Nat) : (finish x vl).Reads reads := by
  unfold finish
  refine .choose fun b => setup_reads (.peek (p_reads _ _) fun mask =>
    .choose fun off => .choose fun init => ?_)
  unfold access
  apply descriptor_reads
  intro d
  have body (ptr : BitVec 64 × BitVec 64) (src : BitVec vl) : (transfer x mask d ptr
      src).Reads reads :=
    store_reads _ _ _ _ _ _
  exact select_reads _ _ (body (b,off) init) (.peek (base_reads x.rn) fun ptr =>
    .peek (offset_reads x.rm) fun v => setup_reads (.peek (z_reads (zt x) vl) (body (ptr,v))))

theorem allReads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 2095 [] (body b x)).Reads reads := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    split
    · exact rejectedReads b
    exact sveBody_reads b _ incl (finish_reads x n)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end St1bBr

namespace Ld1bBi
open IsaWitness.Std.SveV1.Ld1bBi

private theorem finish_reads (x : Fields) (vl : Nat) : (finish x vl).Reads reads := by
  unfold finish
  refine .choose fun b => setup_reads (.peek (p_reads _ _) fun mask =>
    .choose fun init => .choose fun data => ?_)
  unfold access
  apply descriptor_reads
  intro d
  have body (ptr : BitVec 64) : (transfer x mask init data d ptr).Reads reads :=
    load_reads _ _ _ _ _ _ _
  exact select_reads _ _ (body b) (.peek (base_reads x.rn) body)

theorem allReads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 1960 [] (body b x)).Reads reads := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    exact sveBody_reads b _ incl (finish_reads x n)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end Ld1bBi

namespace Ld1bBr
open IsaWitness.Std.SveV1.Ld1bBr

private theorem offset_reads (rm : BitVec 5) :
    ∀ a b, Agree reads a b → offset rm a = offset rm b := by
  intro a b h
  by_cases hz : rm.toNat = 31
  · simp [offset, hz]
  · simpa [offset, base, hz] using base_reads rm a b h

private theorem finish_reads (x : Fields) (vl : Nat) : (finish x vl).Reads reads := by
  unfold finish
  refine .choose fun b => setup_reads (.peek (p_reads _ _) fun mask =>
    .choose fun init => .choose fun data => .choose fun off => ?_)
  unfold access
  apply descriptor_reads
  intro d
  have body (ptr : BitVec 64 × BitVec 64) : (transfer x mask init data d ptr).Reads reads :=
    load_reads _ _ _ _ _ _ _
  exact select_reads _ _ (body (b,off)) (.peek (base_reads x.rn) fun ptr =>
    .peek (offset_reads x.rm) fun v => body (ptr,v))

theorem allReads : program.Every (·.Reads program.reads) := by
  intro c hc real inst x
  have both (b : Bool) : (BtiStep.decodePrefix 1899 [] (body b x)).Reads reads := by
    apply BtiStep.prefix_reads
    apply vlReads incl
    intro n
    split
    · exact rejectedReads b
    exact sveBody_reads b _ incl (finish_reads x n)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true

end Ld1bBr

end IsaWitness.Forms.Impl.Forms.Sve
