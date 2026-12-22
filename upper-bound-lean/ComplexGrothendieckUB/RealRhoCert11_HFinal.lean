module

public import ComplexGrothendieckUB.RealRhoCert11IntData
import ComplexGrothendieckUB.RealRhoCert17_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable11_final_ok :
    (dyMulSparse 215 realRhoP11Dy realRhoH11_3).map (dyMul dyPi) = realRhoTable11 := by
  decide +kernel

end ComplexGrothendieckUB
