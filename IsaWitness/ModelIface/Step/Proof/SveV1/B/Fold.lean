/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BWalk
public import IsaWitness.Forms.Interface.SveV1.B
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false

theorem walkFold {α β : Type} (active : Nat → Bool) (call : Nat → SailM α)
    (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog)
    (advance : Nat → β → α → β) (skip : Nat → β → β)
    (next : ∀ i b k s, (step i b k).run s =
      if active i then (call i >>= fun v => (k (advance i b v)).run) s else (k (skip i b)).run s)
    (n i : Nat) (b : β) (s : State) :
    let ids := (List.range' i n).filter active
    let pass := fun j u t => ∃ v, call j u = .ok v t
    let run := (walk step finish n i b).run s
    (∃ u v, ByteFold pass (fun _ _ _ => False) ids s u ids none ∧ run = (finish v).run u) ∨
    ∃ done j e t, ByteFold pass (fun k x y => call k x = .error e y) ids s t done (some j) ∧
      run = .error e t := by
  dsimp only
  induction n generalizing i b s with
  | zero => exact .inl ⟨s,b,.done _,rfl⟩
  | succ n ih =>
    rw [walk, next, List.range', List.filter_cons]
    cases h : active i
    · simp only [Bool.false_eq_true, ite_false]
      exact ih _ _ _
    · simp only [ite_true, bind, EStateM.bind]
      cases hc : call i s with
      | error e t => exact .inr ⟨[],i,e,t,.stop hc,rfl⟩
      | ok a u =>
        rcases ih (i+1) (advance i b a) u with ⟨t,v,tail,eq⟩ | ⟨ds,j,e,t,tail,eq⟩
        · exact .inl ⟨t,v,.next ⟨a,hc⟩ tail,eq⟩
        · exact .inr ⟨i::ds,j,e,t,.next ⟨a,hc⟩ tail,eq⟩

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem storeFold {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (s : State) :
    let ids := (List.range' (0 : Nat) lanes).filter fun i : Nat => Mask.active mask w i
    let call := fun i : Nat => Mem_set (addr i) 1 acc (lowByte src w i)
    let pass := fun i u t => ∃ v, call i u = .ok v t
    let run := (store mask src w lanes addr acc).run s
    (∃ t, ByteFold pass (fun _ _ _ => False) ids s t ids none ∧ run = .ok () t) ∨
    ∃ done i e t, ByteFold pass (fun j x y => call j x = .error e y) ids s t done (some i) ∧
      run = .error e t := by
  have h := walkFold (fun i => Mask.active mask w i)
    (fun i => Mem_set (addr i) 1 acc (lowByte src w i))
    (storeStep mask src w addr acc) (fun _ => .done)
    (fun _ _ _ => ()) (fun _ _ => ()) (by
      intro i b k u
      unfold storeStep
      split
      · rw [hProg.run_call]
        simp only [Call.run, Mem.Call.run, bind, EStateM.bind]
        cases Mem_set (addr i) 1 acc (lowByte src w i) u <;> rfl
      · rfl) lanes 0 () s
  rcases h with ⟨t,_,hs,eq⟩ | hf
  · exact .inl ⟨t,hs,eq.trans (hProg.run_done t)⟩
  · exact .inr hf

theorem loadFold {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (s : State) :
    let ids := (List.range' 0 lanes).filter fun i : Nat => Mask.active mask 8 i
    let call := fun i : Nat => Mem_read (addr i) 1 acc
    let pass := fun i u t => ∃ v, call i u = .ok v t
    let run := (load mask zt lanes addr acc data result).run s
    (∃ u v, ByteFold pass (fun _ _ _ => False) ids s u ids none ∧
      run = (writeZ zt (v : BitVec vl)).run u) ∨
    ∃ done i e t, ByteFold pass (fun j x y => call j x = .error e y) ids s t done (some i) ∧
      run = .error e t := by
  have h := walkFold (fun i => Mask.active mask 8 i)
    (fun i => Mem_read (addr i) 1 acc)
    (loadStep (vl := vl) mask addr acc) (fun b => writeZ zt b.2)
    (fun i b v => (v, Fill.put i v b.2)) (fun i b => (b.1, Fill.put i 0#8 b.2)) (by
      intro i b k u
      unfold loadStep
      split
      · rw [hProg.run_call]
        simp only [Call.run, Mem.Call.run, bind, EStateM.bind]
        cases Mem_read (addr i) 1 acc u <;> rfl
      · rfl) lanes 0 (data,result) s
  rcases h with ⟨u,b,hs,eq⟩ | hf
  · exact .inl ⟨u,b.2,hs,eq⟩
  · exact .inr hf

end IsaWitness.Std.SveV1.Bytes
