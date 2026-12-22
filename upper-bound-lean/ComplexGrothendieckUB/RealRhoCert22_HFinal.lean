module

public import ComplexGrothendieckUB.RealRhoCert22IntData
import ComplexGrothendieckUB.RealRhoCert35_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable22_final_ok :
    (dyMulSparse 162 realRhoP22Dy realRhoH22_2).map (dyMul dyPi) = realRhoTable22 := by
  decide +kernel

end ComplexGrothendieckUB
