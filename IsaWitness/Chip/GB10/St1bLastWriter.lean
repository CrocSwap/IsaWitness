/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiStoreTrace
import all IsaWitness.Std.Forms.Sve.Bytes.Completed
import IsaWitness.Std.Forms.Sve.Bytes.Prefix
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

private theorem lastByte (call : Nat → SailM Unit) (value : Nat → BitVec 8)
    (pa : Nat) (hits : Nat → Bool) (is : List Nat) (s t : State)
    (walk : Completed call is s t)
    (step : ∀ pre i tail a b, is = pre ++ i :: tail → Completed call pre s a →
      call i a = .ok () b → Completed call tail b t →
      b.mem.get? pa = if hits i then some (value i) else a.mem.get? pa) :
    t.mem.get? pa = match is.reverse.find? hits with
      | some i => some (value i)
      | none => s.mem.get? pa := by
  induction walk with
  | nil => rfl
  | @cons i tail s v u t ok rest ih =>
    cases v
    have first := step [] i tail s u rfl (.nil _) ok rest
    have next := ih (by
      intro pre j post a b eq done ran after
      exact step (i :: pre) j post a b (congrArg (List.cons i) eq) (.cons ok done) ran after)
    rw [next,List.reverse_cons,List.find?_append]
    cases e : tail.reverse.find? hits with
    | some j => rfl
    | none =>
      cases hit : hits i <;> simp [hit] at first ⊢ <;> exact first

/-- For a physical byte whose projection is preserved on non-hits and
replaced on hits along this actual walk, the final value comes from the
last matching active lane. With no hit the fetch-updated byte remains. -/
theorem gb10_st1b_last_writer {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba8,0xe400e000#32),(0xa1bac,0xe401e401#32),
       (0xa1ca8,0xe400e000#32),(0xa1cac,0xe401e401#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ (x : Fields) (sF sX t y : State), ∃ drawn accW pa update,
      encode x = w ∧ width x = 8 ∧ ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
      y.mem = applyUpdate c.ee s.mem update ∧ y.regs = Register.SEE.set st1bBi.seeIndex sX.regs ∧
      SveByteWriteQ y 1 accW ∧ final.mem = t.mem ∧
      (let vl := (SimdLength.lengthAt s.regs).toNat
       let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
       let src := zValue (zt x) vl s.regs
       let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)

       let is := (List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m 8 j
       let call := fun i : Nat => Mem_set (addr i) 1 accW (lowByte src 8 i)
       Completed call is y t ∧
       ∀ (p : Nat) (hits : Nat → Bool),
         (∀ pre i tail a b, is = pre ++ i :: tail → Completed call pre y a →
           call i a = .ok () b → Completed call tail b t →
           b.mem.get? p = if hits i then some (lowByte src 8 i) else a.mem.get? p) →
         final.mem.get? p = match is.reverse.find? hits with
           | some i => some (lowByte src 8 i)
           | none => (applyUpdate c.ee s.mem update).get? p) := by
  obtain ⟨x,sF,sX,t,y,drawn,d,pa,upd,word,byte,reach,dec,tr,mem,regs,q,post,walk⟩ :=
    gb10_st1bBi_store_trace H matched aligned view site ok user
  refine ⟨x,sF,sX,t,y,drawn,d,pa,upd,word,byte,reach,dec,tr,mem,regs,q,post,?_⟩
  intro vl m src addr is call
  change Completed (fun j => Mem_set (addr j) 1 d (lowByte src (width x) j))
    ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) y t at walk
  rw [byte] at walk
  refine ⟨walk,?_⟩
  intro p hits step
  rw [post,← mem]
  exact lastByte call (fun i => lowByte src 8 i) p hits is y t walk step

end IsaWitness.Chip.GB10
end
