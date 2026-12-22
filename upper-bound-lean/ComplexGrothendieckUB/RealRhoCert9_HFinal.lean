module

public import ComplexGrothendieckUB.RealRhoCert9IntData
import ComplexGrothendieckUB.RealRhoCert26_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable9_final_ok :
    (dyMulSparse 313 realRhoP9Dy realRhoH9_5).map (dyMul dyPi) = realRhoTable9 := by
  decide +kernel

end ComplexGrothendieckUB
