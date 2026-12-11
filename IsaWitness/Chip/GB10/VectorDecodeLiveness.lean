/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorLogicalNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorArithmeticNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorTransferNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorPermuteNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorArithmetic
open IsaWitness.Std.Forms.VectorTransfer IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem vectorDecode_noME {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (sites : List Nat) (s : State) (ready : UserReady form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (source : let t := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      AdvSimdAccessEdge t → TakenBtiEdge t → NoME (__DecodeExecute (real := real) .__A64 word) s) :
    NoME (__DecodeExecute (real := real) .__A64 word) s :=
  source (gb10_advSimdAccessEdge_atPrefix sites s ready debug encoding matched)
    (gb10_takenBtiEdge_of_matches sites s ready debug encoding matched)

theorem gb10_andVector_noME {real : Type} [SailReal real] (x : And.Fields) (s : State)
    (ready : UserReady And.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (And.encode x)) s :=
  vectorDecode_noME (And.encode x) [] s ready debug encoding matched (andVector_noME x s ready debug)

theorem gb10_bicRegVector_noME {real : Type} [SailReal real] (x : BicReg.Fields) (s : State)
    (ready : UserReady BicReg.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (BicReg.encode x)) s :=
  vectorDecode_noME (BicReg.encode x) [] s ready debug encoding matched (bicRegVector_noME x s ready debug)

theorem gb10_orrRegVector_noME {real : Type} [SailReal real] (x : OrrReg.Fields) (s : State)
    (ready : UserReady OrrReg.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (OrrReg.encode x)) s :=
  vectorDecode_noME (OrrReg.encode x) [] s ready debug encoding matched (orrRegVector_noME x s ready debug)

theorem gb10_bifVector_noME {real : Type} [SailReal real] (x : Bif.Fields) (s : State)
    (ready : UserReady Bif.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Bif.encode x)) s :=
  vectorDecode_noME (Bif.encode x) [4000] s ready debug encoding matched (bifVector_noME x s ready debug)

theorem gb10_bitVector_noME {real : Type} [SailReal real] (x : Bit.Fields) (s : State)
    (ready : UserReady Bit.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Bit.encode x)) s :=
  vectorDecode_noME (Bit.encode x) [4001] s ready debug encoding matched (bitVector_noME x s ready debug)

theorem gb10_bslVector_noME {real : Type} [SailReal real] (x : Bsl.Fields) (s : State)
    (ready : UserReady Bsl.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Bsl.encode x)) s :=
  vectorDecode_noME (Bsl.encode x) [4002] s ready debug encoding matched (bslVector_noME x s ready debug)

theorem gb10_eorVector_noME {real : Type} [SailReal real] (x : Eor.Fields) (s : State)
    (ready : UserReady Eor.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Eor.encode x)) s :=
  vectorDecode_noME (Eor.encode x) [4003] s ready debug encoding matched (eorVector_noME x s ready debug)

theorem gb10_notVector_noME {real : Type} [SailReal real] (x : Not.Fields) (s : State)
    (ready : UserReady Not.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Not.encode x)) s :=
  vectorDecode_noME (Not.encode x) [] s ready debug encoding matched (notVector_noME x s ready debug)

theorem gb10_movi_noME {real : Type} [SailReal real] (x : Movi.Fields) (s : State)
    (ready : UserReady Movi.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Movi.encode x)) s :=
  vectorDecode_noME (Movi.encode x) (Movi.preSites x) s ready debug encoding matched (fun access taken => movi_noME x s ready debug (fun _ => access) taken)

theorem gb10_bicImmVector_noME {real : Type} [SailReal real] (x : BicImm.Fields) (s : State)
    (ready : UserReady BicImm.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (BicImm.encode x)) s :=
  vectorDecode_noME (BicImm.encode x) (BicImm.preSites x) s ready debug encoding matched (fun access taken => bicImmVector_noME x s ready debug (fun _ => access) taken)

theorem gb10_addVector_noME {real : Type} [SailReal real] (x : AddVector.Fields) (s : State)
    (ready : UserReady AddVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (AddVector.encode x)) s :=
  vectorDecode_noME (AddVector.encode x) [] s ready debug encoding matched (addVector_noME x s ready debug)

theorem gb10_addv_noME {real : Type} [SailReal real] (x : Addv.Fields) (s : State)
    (ready : UserReady Addv.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Addv.encode x)) s :=
  vectorDecode_noME (Addv.encode x) [] s ready debug encoding matched (addv_noME x s ready debug)

theorem gb10_cmeqReg_noME {real : Type} [SailReal real] (x : CmeqReg.Fields) (s : State)
    (ready : UserReady CmeqReg.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (CmeqReg.encode x)) s :=
  vectorDecode_noME (CmeqReg.encode x) (CmeqReg.decodeSites x) s ready debug encoding matched (cmeqReg_noME x s ready debug)

theorem gb10_cmeqZero_noME {real : Type} [SailReal real] (x : CmeqZero.Fields) (s : State)
    (ready : UserReady CmeqZero.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (CmeqZero.encode x)) s :=
  vectorDecode_noME (CmeqZero.encode x) (CmeqZero.decodeSites x) s ready debug encoding matched (cmeqZero_noME x s ready debug)

theorem gb10_cmgeZero_noME {real : Type} [SailReal real] (x : CmgeZero.Fields) (s : State)
    (ready : UserReady CmgeZero.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (CmgeZero.encode x)) s :=
  vectorDecode_noME (CmgeZero.encode x) (CmgeZero.decodeSites x) s ready debug encoding matched (cmgeZero_noME x s ready debug)

theorem gb10_cmhi_noME {real : Type} [SailReal real] (x : Cmhi.Fields) (s : State)
    (ready : UserReady Cmhi.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Cmhi.encode x)) s :=
  vectorDecode_noME (Cmhi.encode x) (Cmhi.decodeSites x) s ready debug encoding matched (cmhi_noME x s ready debug)

theorem gb10_cmltZero_noME {real : Type} [SailReal real] (x : CmltZero.Fields) (s : State)
    (ready : UserReady CmltZero.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (CmltZero.encode x)) s :=
  vectorDecode_noME (CmltZero.encode x) (CmltZero.decodeSites x) s ready debug encoding matched (cmltZero_noME x s ready debug)

theorem gb10_cnt_noME {real : Type} [SailReal real] (x : Cnt.Fields) (s : State)
    (ready : UserReady Cnt.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Cnt.encode x)) s :=
  vectorDecode_noME (Cnt.encode x) [] s ready debug encoding matched (cnt_noME x s ready debug)

theorem gb10_shlVector_noME {real : Type} [SailReal real] (x : ShlVector.Fields) (s : State)
    (ready : UserReady ShlVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (ShlVector.encode x)) s :=
  vectorDecode_noME (ShlVector.encode x) [] s ready debug encoding matched (shlVector_noME x s ready debug)

theorem gb10_umaxp_noME {real : Type} [SailReal real] (x : Umaxp.Fields) (s : State)
    (ready : UserReady Umaxp.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Umaxp.encode x)) s :=
  vectorDecode_noME (Umaxp.encode x) [] s ready debug encoding matched (umaxp_noME x s ready debug)

theorem gb10_ushll_noME {real : Type} [SailReal real] (x : Ushll.Fields) (s : State)
    (ready : UserReady Ushll.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Ushll.encode x)) s :=
  vectorDecode_noME (Ushll.encode x) [] s ready debug encoding matched (ushll_noME x s ready debug)

theorem gb10_xtn_noME {real : Type} [SailReal real] (x : Xtn.Fields) (s : State)
    (ready : UserReady Xtn.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Xtn.encode x)) s :=
  vectorDecode_noME (Xtn.encode x) [] s ready debug encoding matched (xtn_noME x s ready debug)

theorem gb10_addpScalar_noME {real : Type} [SailReal real] (x : AddpScalar.Fields) (s : State)
    (ready : UserReady AddpScalar.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (AddpScalar.encode x)) s :=
  vectorDecode_noME (AddpScalar.encode x) [] s ready debug encoding matched (addpScalar_noME x s ready debug)

theorem gb10_addpVector_noME {real : Type} [SailReal real] (x : AddpVector.Fields) (s : State)
    (ready : UserReady AddpVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (AddpVector.encode x)) s :=
  vectorDecode_noME (AddpVector.encode x) [] s ready debug encoding matched (addpVector_noME x s ready debug)

theorem gb10_cmgeZeroScalar_noME {real : Type} [SailReal real] (x : CmgeZeroScalar.Fields) (s : State)
    (ready : UserReady CmgeZeroScalar.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (CmgeZeroScalar.encode x)) s :=
  vectorDecode_noME (CmgeZeroScalar.encode x) (CmgeZeroScalar.decodeSites x) s ready debug encoding matched (cmgeZeroScalar_noME x s ready debug)

theorem gb10_cmhs_noME {real : Type} [SailReal real] (x : Cmhs.Fields) (s : State)
    (ready : UserReady Cmhs.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Cmhs.encode x)) s :=
  vectorDecode_noME (Cmhs.encode x) (Cmhs.decodeSites x) s ready debug encoding matched (cmhs_noME x s ready debug)

theorem gb10_rev32_noME {real : Type} [SailReal real] (x : Rev32.Fields) (s : State)
    (ready : UserReady Rev32.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Rev32.encode x)) s :=
  vectorDecode_noME (Rev32.encode x) [] s ready debug encoding matched (rev32_noME x s ready debug)

theorem gb10_rev64_noME {real : Type} [SailReal real] (x : Rev64.Fields) (s : State)
    (ready : UserReady Rev64.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Rev64.encode x)) s :=
  vectorDecode_noME (Rev64.encode x) [] s ready debug encoding matched (rev64_noME x s ready debug)

theorem gb10_saddl_noME {real : Type} [SailReal real] (x : Saddl.Fields) (s : State)
    (ready : UserReady Saddl.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Saddl.encode x)) s :=
  vectorDecode_noME (Saddl.encode x) [] s ready debug encoding matched (saddl_noME x s ready debug)

theorem gb10_shrn_noME {real : Type} [SailReal real] (x : Shrn.Fields) (s : State)
    (ready : UserReady Shrn.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Shrn.encode x)) s :=
  vectorDecode_noME (Shrn.encode x) [] s ready debug encoding matched (shrn_noME x s ready debug)

theorem gb10_sshll_noME {real : Type} [SailReal real] (x : Sshll.Fields) (s : State)
    (ready : UserReady Sshll.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Sshll.encode x)) s :=
  vectorDecode_noME (Sshll.encode x) [] s ready debug encoding matched (sshll_noME x s ready debug)

theorem gb10_subVector_noME {real : Type} [SailReal real] (x : SubVector.Fields) (s : State)
    (ready : UserReady SubVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (SubVector.encode x)) s :=
  vectorDecode_noME (SubVector.encode x) [] s ready debug encoding matched (subVector_noME x s ready debug)

theorem gb10_uadalp_noME {real : Type} [SailReal real] (x : Uadalp.Fields) (s : State)
    (ready : UserReady Uadalp.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Uadalp.encode x)) s :=
  vectorDecode_noME (Uadalp.encode x) [] s ready debug encoding matched (uadalp_noME x s ready debug)

theorem gb10_uaddlp_noME {real : Type} [SailReal real] (x : Uaddlp.Fields) (s : State)
    (ready : UserReady Uaddlp.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Uaddlp.encode x)) s :=
  vectorDecode_noME (Uaddlp.encode x) [] s ready debug encoding matched (uaddlp_noME x s ready debug)

theorem gb10_uaddw_noME {real : Type} [SailReal real] (x : Uaddw.Fields) (s : State)
    (ready : UserReady Uaddw.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Uaddw.encode x)) s :=
  vectorDecode_noME (Uaddw.encode x) [] s ready debug encoding matched (uaddw_noME x s ready debug)

theorem gb10_umaxv_noME {real : Type} [SailReal real] (x : Umaxv.Fields) (s : State)
    (ready : UserReady Umaxv.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Umaxv.encode x)) s :=
  vectorDecode_noME (Umaxv.encode x) [] s ready debug encoding matched (umaxv_noME x s ready debug)

theorem gb10_ushl_noME {real : Type} [SailReal real] (x : Ushl.Fields) (s : State)
    (ready : UserReady Ushl.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Ushl.encode x)) s :=
  vectorDecode_noME (Ushl.encode x) [] s ready debug encoding matched (ushl_noME x s ready debug)

theorem gb10_ushrVector_noME {real : Type} [SailReal real] (x : UshrVector.Fields) (s : State)
    (ready : UserReady UshrVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (UshrVector.encode x)) s :=
  vectorDecode_noME (UshrVector.encode x) [] s ready debug encoding matched (ushrVector_noME x s ready debug)

theorem gb10_ushrScalar_noME {real : Type} [SailReal real] (x : UshrScalar.Fields) (s : State)
    (ready : UserReady UshrScalar.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (UshrScalar.encode x)) s :=
  vectorDecode_noME (UshrScalar.encode x) [] s ready debug encoding matched (ushrScalar_noME x s ready debug)

theorem gb10_dupScalar_noME {real : Type} [SailReal real] (x : DupScalar.Fields) (s : State)
    (ready : UserReady DupScalar.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (DupScalar.encode x)) s :=
  vectorDecode_noME (DupScalar.encode x) [] s ready debug encoding matched (dupScalar_noME x s ready debug)

theorem gb10_dupGeneral_noME {real : Type} [SailReal real] (x : DupGeneral.Fields) (s : State)
    (ready : UserReady DupGeneral.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (DupGeneral.encode x)) s :=
  vectorDecode_noME (DupGeneral.encode x) [] s ready debug encoding matched (dupGeneral_noME x s ready debug)

theorem gb10_insVector_noME {real : Type} [SailReal real] (x : InsVector.Fields) (s : State)
    (ready : UserReady InsVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (InsVector.encode x)) s :=
  vectorDecode_noME (InsVector.encode x) [] s ready debug encoding matched (insVector_noME x s ready debug)

theorem gb10_insGeneral_noME {real : Type} [SailReal real] (x : InsGeneral.Fields) (s : State)
    (ready : UserReady InsGeneral.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (InsGeneral.encode x)) s :=
  vectorDecode_noME (InsGeneral.encode x) [] s ready debug encoding matched (insGeneral_noME x s ready debug)

theorem gb10_dupVector_noME {real : Type} [SailReal real] (x : DupVector.Fields) (s : State)
    (ready : UserReady DupVector.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (DupVector.encode x)) s :=
  vectorDecode_noME (DupVector.encode x) [] s ready debug encoding matched (dupVector_noME x s ready debug)

theorem gb10_tbl_noME {real : Type} [SailReal real] (x : Tbl.Fields) (s : State)
    (ready : UserReady Tbl.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Tbl.encode x)) s :=
  vectorDecode_noME (Tbl.encode x) [] s ready debug encoding matched (tbl_noME x s ready debug)

theorem gb10_umov_noME {real : Type} [SailReal real] (x : Umov.Fields) (s : State)
    (ready : UserReady Umov.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Umov.encode x)) s :=
  vectorDecode_noME (Umov.encode x) [] s ready debug encoding matched (umov_noME x s ready debug)

theorem gb10_uzp1_noME {real : Type} [SailReal real] (x : Uzp1.Fields) (s : State)
    (ready : UserReady Uzp1.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Uzp1.encode x)) s :=
  vectorDecode_noME (Uzp1.encode x) [] s ready debug encoding matched (uzp1_noME x s ready debug)

theorem gb10_ext_noME {real : Type} [SailReal real] (x : Ext.Fields) (s : State)
    (ready : UserReady Ext.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Ext.encode x)) s :=
  vectorDecode_noME (Ext.encode x) [] s ready debug encoding matched (ext_noME x s ready debug)

theorem gb10_zip1_noME {real : Type} [SailReal real] (x : Zip1.Fields) (s : State)
    (ready : UserReady Zip1.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Zip1.encode x)) s :=
  vectorDecode_noME (Zip1.encode x) [] s ready debug encoding matched (zip1_noME x s ready debug)

end IsaWitness.Chip.GB10
end
