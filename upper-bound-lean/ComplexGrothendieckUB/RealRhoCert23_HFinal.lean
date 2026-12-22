module

public import ComplexGrothendieckUB.RealRhoCert23IntData
import ComplexGrothendieckUB.RealRhoCert10_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable23_final_ok :
    (dyMulSparse 145 realRhoP23Dy realRhoH23_2).map (dyMul dyPi) = realRhoTable23 := by
  decide +kernel

end ComplexGrothendieckUB
