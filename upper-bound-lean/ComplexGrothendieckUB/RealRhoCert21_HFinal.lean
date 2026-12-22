module

public import ComplexGrothendieckUB.RealRhoCert21IntData
import ComplexGrothendieckUB.RealRhoCert9_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable21_final_ok :
    (dyMulSparse 161 realRhoP21Dy realRhoH21_2).map (dyMul dyPi) = realRhoTable21 := by
  decide +kernel

end ComplexGrothendieckUB
