module
public import IsaWitness.ModelIface.Core.P.SailLib
public section
/-! # IsaWitness.ModelIface.Core.Export.SailLib ([X])

Release discharges `SailLibLaws` with this. -/
namespace IsaWitness.ModelIface.Core.Export

theorem sailLibLaws : IsaWitness.ModelIface.SailEq.SailLibLaws := P.sailLibLaws_holds

end IsaWitness.ModelIface.Core.Export
