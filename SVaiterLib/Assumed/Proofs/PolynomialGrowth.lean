import SVaiterLib.Assumed.PolynomialGrowth
import SVaiterLib.Semialgebraic.Growth.Main

/-!
# Proof of the assumed result `Assumed.PolynomialGrowth`

From `Semialgebraic.exists_polynomial_growth` (`SVaiterLib/Semialgebraic/Growth/Main.lean`) with `ι := Fin n`.
-/

namespace SVaiterLib.Assumed

/-- `Assumed.PolynomialGrowth` is proved. -/
instance instPolynomialGrowth : PolynomialGrowth :=
  ⟨fun hf hb => _root_.Semialgebraic.exists_polynomial_growth hf hb⟩

end SVaiterLib.Assumed
