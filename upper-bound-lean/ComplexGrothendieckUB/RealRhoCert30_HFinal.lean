module

public import ComplexGrothendieckUB.RealRhoCert30IntData
import ComplexGrothendieckUB.RealRhoCert4_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable30_final_ok :
    (dyMulSparse 203 realRhoP30Dy realRhoH30_3).map (dyMul dyPi) = realRhoTable30 := by
  decide +kernel

end ComplexGrothendieckUB
