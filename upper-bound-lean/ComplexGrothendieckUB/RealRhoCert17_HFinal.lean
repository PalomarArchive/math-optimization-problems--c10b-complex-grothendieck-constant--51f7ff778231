module

public import ComplexGrothendieckUB.RealRhoCert17IntData
import ComplexGrothendieckUB.RealRhoCert8_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable17_final_ok :
    (dyMulSparse 226 realRhoP17Dy realRhoH17_4).map (dyMul dyPi) = realRhoTable17 := by
  decide +kernel

end ComplexGrothendieckUB
