module

public import ComplexGrothendieckUB.RealRhoCert14IntData
import ComplexGrothendieckUB.RealRhoCert22_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable14_final_ok :
    (dyMulSparse 238 realRhoP14Dy realRhoH14_4).map (dyMul dyPi) = realRhoTable14 := by
  decide +kernel

end ComplexGrothendieckUB
