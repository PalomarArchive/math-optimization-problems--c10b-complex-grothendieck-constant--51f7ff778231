module

public import ComplexGrothendieckUB.RealRhoCert29IntData
import ComplexGrothendieckUB.RealRhoCert21_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable29_final_ok :
    (dyMulSparse 166 realRhoP29Dy realRhoH29_2).map (dyMul dyPi) = realRhoTable29 := by
  decide +kernel

end ComplexGrothendieckUB
