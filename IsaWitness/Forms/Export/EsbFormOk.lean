/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Forms.Table.EsbFormOk

/-!
# [X] Forms `EsbFormOk` export (D1009)

Exports the form-level facts discharging `EsbRunR.EsbFormOk s3Canon` at `Release` (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.EsbFormOk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Table.EsbFormOk

public section

abbrev NotEsbCallF {α : Type} := @IsaWitness.Forms.Table.EsbFormOk.NotEsbCallF α
abbrev userSysForms := IsaWitness.Forms.Table.EsbFormOk.userSysForms

theorem nonUserSys_noUserSys (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hNU : f ∉ userSysForms) : CallKind.userSys ∉ d.calls :=
  IsaWitness.Forms.Table.EsbFormOk.nonUserSys_noUserSys f d hd hNU

theorem callArgs_notEsb_of_noUserSys {cs : List CallKind} (h : CallKind.userSys ∉ cs)
    {p : Prog} (hC : p.Calls cs) {G : ArmFull.Regs → Prop} :
    p.CallArgs NotEsbCallF G :=
  IsaWitness.Forms.Table.EsbFormOk.callArgs_notEsb_of_noUserSys h hC

theorem userSys_nonEsb_notEsbCall (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hU : f ∈ userSysForms) (hne : f ≠ .esb_aarch64_instrs_system_hints) :
    d.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) :=
  IsaWitness.Forms.Table.EsbFormOk.userSys_nonEsb_notEsbCall f d hd hU hne

theorem esb_encode_eq (d : FormData .esb_aarch64_instrs_system_hints)
    (hd : fullData .esb_aarch64_instrs_system_hints = some d) (x : d.Fields) :
    d.encode x = 0xD503221F#32 :=
  IsaWitness.Forms.Table.EsbFormOk.esb_encode_eq d hd x

theorem esb_writes_calls (d : FormData .esb_aarch64_instrs_system_hints)
    (hd : fullData .esb_aarch64_instrs_system_hints = some d) :
    d.writes = (IsaWitness.Forms.Impl.UserView.userLocs ++ [.bInt .SEE]) ∧
    d.calls = [.branchTargetException, .userSys] :=
  IsaWitness.Forms.Table.EsbFormOk.esb_writes_calls d hd

end

end IsaWitness.Forms.Export.EsbFormOk
