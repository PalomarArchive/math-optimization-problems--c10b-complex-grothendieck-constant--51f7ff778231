module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert7_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable42_final_ok :
    (dyMulSparse 297 realRhoP42Dy realRhoH42_6).map (dyMul dyPi) = realRhoTable42 := by
  decide +kernel

end ComplexGrothendieckUB
