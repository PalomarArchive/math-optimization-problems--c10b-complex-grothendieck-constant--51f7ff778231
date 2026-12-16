module

public import ComplexGrothendieckUB.RealRhoCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2G2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable2_final_ok :
    (dyMulSparse 91 realRhoP2Dy realRhoH2_2).map (dyMul dyPi) = realRhoTable2 := by
  decide +kernel

end ComplexGrothendieckUB
