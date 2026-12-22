module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.RealRhoCert32_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable33_final_ok :
    (dyMulSparse 298 realRhoP33Dy realRhoH33_6).map (dyMul dyPi) = realRhoTable33 := by
  decide +kernel

end ComplexGrothendieckUB
