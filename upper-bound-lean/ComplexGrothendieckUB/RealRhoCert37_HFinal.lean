module

public import ComplexGrothendieckUB.RealRhoCert37IntData
import ComplexGrothendieckUB.RealRhoCert23_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable37_final_ok :
    (dyMulSparse 170 realRhoP37Dy realRhoH37_2).map (dyMul dyPi) = realRhoTable37 := by
  decide +kernel

end ComplexGrothendieckUB
