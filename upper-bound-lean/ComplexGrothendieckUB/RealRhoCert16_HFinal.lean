module

public import ComplexGrothendieckUB.RealRhoCert16IntData
import ComplexGrothendieckUB.RealRhoCert11_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable16_final_ok :
    (dyMulSparse 202 realRhoP16Dy realRhoH16_3).map (dyMul dyPi) = realRhoTable16 := by
  decide +kernel

end ComplexGrothendieckUB
