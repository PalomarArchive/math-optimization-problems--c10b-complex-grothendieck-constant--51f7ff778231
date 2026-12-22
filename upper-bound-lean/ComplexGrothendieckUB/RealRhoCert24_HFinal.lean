module

public import ComplexGrothendieckUB.RealRhoCert24IntData
import ComplexGrothendieckUB.RealRhoCert14_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable24_final_ok :
    (dyMulSparse 154 realRhoP24Dy realRhoH24_2).map (dyMul dyPi) = realRhoTable24 := by
  decide +kernel

end ComplexGrothendieckUB
