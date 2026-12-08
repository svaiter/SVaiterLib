import SVaiterLib.Assumed.TarskiSeidenberg
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Proof of the assumed result `Assumed.TarskiSeidenberg`

From TauCeti: `TauCeti.IsSemialgebraic.image_comp_inl`, with TauCeti's instance
`TauCeti.HasSemialgebraicProjections ℝ` (cylindrical algebraic decomposition, `CAD/Existence.lean`).
The `[Fintype α]` binder of the class is not needed by the proof.
-/

namespace SVaiterLib.Assumed

/-- `Assumed.TarskiSeidenberg` is proved (TauCeti, cylindrical algebraic decomposition). -/
instance instTarskiSeidenberg : TarskiSeidenberg :=
  ⟨fun hS => TauCeti.IsSemialgebraic.image_comp_inl hS⟩

end SVaiterLib.Assumed
