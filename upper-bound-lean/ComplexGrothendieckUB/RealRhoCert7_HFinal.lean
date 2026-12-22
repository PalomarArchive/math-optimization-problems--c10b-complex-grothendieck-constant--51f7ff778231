module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert9_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable7_final_ok :
    (dyMulSparse 361 realRhoP7Dy realRhoH7_14).map (dyMul dyPi) = realRhoTable7 := by
  decide +kernel

end ComplexGrothendieckUB
