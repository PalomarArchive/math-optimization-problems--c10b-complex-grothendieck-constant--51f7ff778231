module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.RealRhoCert4_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable34_final_ok :
    (dyMulSparse 291 realRhoP34Dy realRhoH34_6).map (dyMul dyPi) = realRhoTable34 := by
  decide +kernel

end ComplexGrothendieckUB
