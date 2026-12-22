module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert10_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable12_final_ok :
    (dyMulSparse 183 realRhoP12Dy realRhoH12_11).map (dyMul dyPi) = realRhoTable12 := by
  decide +kernel

end ComplexGrothendieckUB
