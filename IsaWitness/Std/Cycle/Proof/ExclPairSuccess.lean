/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ExclQuantityPost
public import IsaWitness.Std.Cycle.Proof.ExclSecondRead
import all IsaWitness.Std.Cycle.Proof.ExclQuantityPost
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.Kit.Translate.Internal.View

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: a register write between the two reads cannot invalidate the high translation.
theorem exclPairSuccess {x s t u : State} {addr : BitVec 64} {acc : AccessDescriptor} {v : BitVec (8 * 8)}
    (hs : ExecW x s) (hu : ExecW x u)
    (first : MemReadPremise s addr 8 acc)
    (second : MemReadPremise u (Sail.BitVec.addInt addr 8) 8 acc)
    (gpr : acc.acctype = .AccessType_GPR) (ex : acc.exclusive = true)
    (al : IsAligned__1 addr 16 = true)
    (read : Mem_read addr 8 acc s = .ok v t) (mem : u.mem = t.mem) :
    ∃ w y, Mem_read (Sail.BitVec.addInt addr 8) 8 acc u = .ok w y := by
  obtain ⟨c,scope,_,_,rcw,memory,little,width,back⟩ := exclPair_args ex first
  obtain ⟨d,args⟩ := exclPair_args ex second
  obtain ⟨off,lo,hi⟩ := exclPair_align al
  have q : inQuantity16 addr 8 := inQuantity16_of (by omega) (by decide)
  have raw := exclQuantity_post scope gpr memory width q (by rw [ex]; rfl) little
    (by
      intro z _
      rw [show IsAligned__1 addr (↑(8 : Nat)) = true from lo]
      exact ⟨false, z, rfl, rfl, Frame.refl z⟩) (back q)
    (abort_projection_terminal hs (by rw [gpr]; rfl))
  have sizeOK : ((8 : Nat) == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true := by decide
  unfold Mem_read at read
  rcases raw with ⟨a,z,eq,post⟩ | ⟨z,fault,_⟩
  · simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
      Functor.map, EStateM.map, eq, Sail.BitVec.castWidth_eq] at read
    cases read
    rw [show IsAligned__1 addr (↑(8 : Nat)) = true from lo] at post
    obtain ⟨cfg,pa,upd,ok⟩ := exclPair_translate scope.cfg gpr al post
    have cfgEq : d = c := Option.some.inj (args.1.cfg.symm.trans
      ((hu.2.2.2.2.1 _).trans (((hs.2.2.2.2.1 _).symm).trans cfg)))
    subst d
    apply exclSecondRead_ok args hi (pa := pa) (upd := upd)
    unfold memOf
    rw [mem]
    exact ok
  · simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
      Functor.map, EStateM.map, fault] at read
    contradiction

end
end IsaWitness.Std.Cycle.Proof

