module

public import ComplexGrothendieckUB.RealRhoCert36IntData
import ComplexGrothendieckUB.RealRhoCert19_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable36_final_ok :
    (dyMulSparse 196 realRhoP36Dy realRhoH36_3).map (dyMul dyPi) = realRhoTable36 := by
  decide +kernel

end ComplexGrothendieckUB
