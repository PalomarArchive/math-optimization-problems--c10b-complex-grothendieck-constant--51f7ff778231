module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.RealRhoCert13_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable31_final_ok :
    (dyMulSparse 292 realRhoP31Dy realRhoH31_6).map (dyMul dyPi) = realRhoTable31 := by
  decide +kernel

end ComplexGrothendieckUB
