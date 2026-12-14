module
public import IsaWitness.Forms.Proof.SveV1.B.Loop
public import IsaWitness.Forms.Proof.SveV1.P.DupReads
public import IsaWitness.Forms.Common.Data4
public import IsaWitness.Forms.Table.SveV1.AccessGate
public import IsaWitness.Forms.Kit.Reads

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
open IsaWitness.Std IsaWitness.Std.SveV1.Bytes IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit IsaWitness.Forms.Impl.SimdAccess
open IsaWitness.Forms.Impl.SimdLength IsaWitness.Forms.Kit.Reads
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem incl : ∀ l ∈ Cntd.reads, l ∈ reads := list_sub_of_all rfl

theorem setup_reads {p : Prog} (h : p.Reads reads) :
    (testRegs streaming (lengthSetup true p) (lengthSetup false p)).Reads reads :=
  setupReads incl h

theorem zLoc (i : Fin 32) : Loc.z i ∈ reads := List.mem_append_left _ (vector_z i)

theorem p_reads (pg : Fin 16) (p : Nat) : ReadsRegs reads (pValue pg p) := by
  intro a b h
  have same : a._P[pg] = b._P[pg] := by
    have hp := congrArg (fun rs : Regs => rs._P[pg]) (h (.p pg) (by simp [reads]))
    simpa [Loc.copy] using hp
  simp only [pValue, same]

theorem z_reads (zt : Fin 32) (vl : Nat) : ReadsRegs reads (zValue zt vl) := by
  intro a b h
  simp only [zValue, SimdReg.agree_Z h zt (zLoc zt)]

theorem base_reads (rn : BitVec 5) : ReadsRegs reads (base rn) := by
  intro a b h
  unfold base
  by_cases hn : rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ite_true]
    exact agree_SP_EL0 h (by simp [reads, vectorMemoryReads])
  · have lt : rn.toNat < 31 := by have := rn.isLt; omega
    have same := agree_gpr h ⟨rn.toNat,lt⟩ (by simp [reads, vectorMemoryReads,
        Forms.AddSubShift.readsList])
    simp only [show (rn.toNat == 31) = false by simp [hn], Bool.false_eq_true, ite_false,
      Vector.getElem?_eq_getElem lt]
    exact congrArg (fun x => (some x).getD 0) same

theorem load_reads {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    (load mask zt lanes addr acc data result).Reads reads := by
  unfold load
  apply walkAll (fun p => p.Reads reads)
  · intro b
    apply setup_reads
    exact SimdReg.storeWith_reads zt (zLoc zt) (fun _ => b.2) (fun _ => vl)
      (by intro r s h; rfl) (by intro r s h; rfl)
  intro i b k ih
  unfold loadStep
  split
  · exact .call (by intros; rfl) fun _ => ih _
  · exact ih _

theorem store_reads {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    (store mask src w lanes addr acc).Reads reads := by
  unfold store
  apply walkAll (fun p => p.Reads reads) _ _ (fun _ => .done)
  intro i b k ih
  unfold storeStep
  split
  · exact .call (by intros; rfl) ih
  · exact ih _

private theorem vec {r t : Regs} (h : Agree reads r t) : Agree vectorMemoryReads r t :=
  fun l hl => h l (List.mem_append_left _ hl)

theorem descriptor_reads (op : MemOp) (tag : Bool) {k : AccessDescriptor → Prog}
    (tail : ∀ d, (k d).Reads reads) :
    (accSVEProgV2 op false true tag k).Reads reads := by
  refine .choose fun seed => ?_
  have asimd := vector_descriptor_reads op false tag (fun _ => .done) (fun _ => .done)
  cases asimd with
  | choose h =>
    cases h seed with
    | skip sites rest =>
      cases rest with
      | peek descriptor _ =>
        refine .skip (fun r t a => sites r t (vec a)) (.peek ?_ tail)
        intro r t a
        unfold accSVEV2
        have same : Std.Mem.accASIMD0 op false tag seed r =
            Std.Mem.accASIMD0 op false tag seed t := descriptor r t (vec a)
        rw [same]

private theorem aligned {k : Prog} (h : k.Reads reads) : (spCheckProg k).Reads reads := by
  have prior := vectorBase_reads 31#5 (fun _ => .done) (fun _ => .done)
  simp only [baseProg, show (31#5).toNat = 31 by decide, ite_true, spCheckProg] at prior
  cases prior with
  | bump a =>
    cases a with
    | skip sites b =>
      cases b with
      | test cond _ _ =>
        exact .bump (.skip (fun r t ag => sites r t (vec ag))
          (.test (fun r t ag => cond r t (vec ag)) (.call (by intros; rfl) (fun _ => h)) h))

theorem select_reads (rn : BitVec 5) (active : Bool) {idle fetch : Prog}
    (a : idle.Reads reads) (b : fetch.Reads reads) : (selectBase rn active idle
        fetch).Reads reads := by
  unfold selectBase
  split
  · split
    · exact .choose fun check => by split; exact aligned a; exact a
    · exact a
  · split
    · exact aligned b
    · exact b

end IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
