/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.Encode

/-!
# `Forms.Export.CardEncode`: every word matching a form is an encoding of it

The statement of the table's `encode_onto`, from an export module, so that an
instruction card can cite it.
-/

public section
namespace IsaWitness.Forms.Export.CardEncode
set_option autoImplicit false

theorem encode_onto :
    type_of% @IsaWitness.Forms.Export.encode_onto :=
  @IsaWitness.Forms.Export.encode_onto

end IsaWitness.Forms.Export.CardEncode
end
