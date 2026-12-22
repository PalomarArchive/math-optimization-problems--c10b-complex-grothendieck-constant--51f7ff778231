module

public import ComplexGrothendieckUB.RealRhoCert13IntData
import ComplexGrothendieckUB.RealRhoCert16_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable13_final_ok :
    (dyMulSparse 221 realRhoP13Dy realRhoH13_4).map (dyMul dyPi) = realRhoTable13 := by
  decide +kernel

end ComplexGrothendieckUB
