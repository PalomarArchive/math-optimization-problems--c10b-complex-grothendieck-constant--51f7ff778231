module

public import ComplexGrothendieckUB.RealRhoCert8IntData
import ComplexGrothendieckUB.RealRhoCert34_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable8_final_ok :
    (dyMulSparse 261 realRhoP8Dy realRhoH8_5).map (dyMul dyPi) = realRhoTable8 := by
  decide +kernel

end ComplexGrothendieckUB
