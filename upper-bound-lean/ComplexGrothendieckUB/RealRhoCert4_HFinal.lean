module

public import ComplexGrothendieckUB.RealRhoCert4IntData
import ComplexGrothendieckUB.RealRhoCert29_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable4_final_ok :
    (dyMulSparse 139 realRhoP4Dy realRhoH4_3).map (dyMul dyPi) = realRhoTable4 := by
  decide +kernel

end ComplexGrothendieckUB
