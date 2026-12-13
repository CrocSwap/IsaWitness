/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

/-! # Register agreement: projections of `Agree`, for read-footprint (`Prog.Reads`) proofs -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std

theorem regmap_set_self {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) : RegMap.set f k (f k)
    = f := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

theorem agree_gpr {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (i : Fin 31) (hm : Loc.gpr i ∈
    ls) :
    r.gpr[i] = r'.gpr[i] := by
  have := congrArg (fun q : Regs => q.gpr[i]) (h _ hm)
  simpa [Loc.copy] using this

theorem agree_SP_EL0 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (hm : Loc.field .SP_EL0 ∈ ls)
    :
    r.SP_EL0 = r'.SP_EL0 := by
  have := congrArg (fun q : Regs => q.SP_EL0) (h _ hm); simpa [Loc.copy] using this

theorem agree_BTC {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (hm : Loc.field .BTypeCompatible
    ∈ ls) :
    r.BTypeCompatible = r'.BTypeCompatible := by
  have := congrArg (fun q : Regs => q.BTypeCompatible) (h _ hm); simpa [Loc.copy] using this

theorem agree_PC {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (hm : Loc.field ._PC ∈ ls) :
    r._PC = r'._PC := by
  have := congrArg (fun q : Regs => q._PC) (h _ hm); simpa [Loc.copy] using this

theorem agree_BTYPE {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (hm : Loc.pstate .BTYPE ∈ ls)
    :
    r.PSTATE.BTYPE = r'.PSTATE.BTYPE := by
  have := congrArg (fun q : Regs => q.PSTATE.BTYPE) (h _ hm); simpa [Loc.copy, PField.set,
      PField.get] using this

theorem agree_bBool {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_Bool) (hm :
    Loc.bBool k ∈ ls) :
    r.bank_Bool k = r'.bank_Bool k := by
  have := congrArg (fun q : Regs => q.bank_Bool k) (h _ hm); simpa [Loc.copy] using this

theorem agree_b32 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_BitVec_32)
    (hm : Loc.bBitVec_32 k ∈ ls) : r.bank_BitVec_32 k = r'.bank_BitVec_32 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_32 k) (h _ hm); simpa [Loc.copy] using this

theorem agree_b64 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_BitVec_64)
    (hm : Loc.bBitVec_64 k ∈ ls) : r.bank_BitVec_64 k = r'.bank_BitVec_64 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_64 k) (h _ hm); simpa [Loc.copy] using this

end IsaWitness.Std
