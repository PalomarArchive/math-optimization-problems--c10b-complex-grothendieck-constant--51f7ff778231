module

public import ComplexGrothendieckUB.RealRhoCert25IntData
import ComplexGrothendieckUB.RealRhoCert38_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable25_final_ok :
    (dyMulSparse 175 realRhoP25Dy realRhoH25_2).map (dyMul dyPi) = realRhoTable25 := by
  decide +kernel

end ComplexGrothendieckUB
