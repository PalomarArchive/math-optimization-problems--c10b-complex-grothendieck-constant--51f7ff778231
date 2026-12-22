module

public import ComplexGrothendieckUB.RealRhoCert10IntData
import ComplexGrothendieckUB.RealRhoCert17_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable10_final_ok :
    (dyMulSparse 189 realRhoP10Dy realRhoH10_3).map (dyMul dyPi) = realRhoTable10 := by
  decide +kernel

end ComplexGrothendieckUB
