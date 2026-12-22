module

public import ComplexGrothendieckUB.RealRhoCert26IntData
import ComplexGrothendieckUB.RealRhoCert25_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable26_final_ok :
    (dyMulSparse 170 realRhoP26Dy realRhoH26_2).map (dyMul dyPi) = realRhoTable26 := by
  decide +kernel

end ComplexGrothendieckUB
