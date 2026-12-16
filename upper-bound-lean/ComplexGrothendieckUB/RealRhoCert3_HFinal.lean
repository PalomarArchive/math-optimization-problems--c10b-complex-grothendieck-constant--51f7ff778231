module

public import ComplexGrothendieckUB.RealRhoCert3IntData
import ComplexGrothendieckUB.ZeroQuadCert2G2_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable3_final_ok :
    (dyMulSparse 119 realRhoP3Dy realRhoH3_3).map (dyMul dyPi) = realRhoTable3 := by
  decide +kernel

end ComplexGrothendieckUB
