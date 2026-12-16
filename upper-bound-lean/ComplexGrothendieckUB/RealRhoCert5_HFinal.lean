module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.ZeroQuadCert2G2_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable5_final_ok :
    (dyMulSparse 226 realRhoP5Dy realRhoH5_10).map (dyMul dyPi) = realRhoTable5 := by
  decide +kernel

end ComplexGrothendieckUB
