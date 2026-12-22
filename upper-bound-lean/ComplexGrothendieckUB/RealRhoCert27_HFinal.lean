module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.RealRhoCert13_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable27_final_ok :
    (dyMulSparse 289 realRhoP27Dy realRhoH27_6).map (dyMul dyPi) = realRhoTable27 := by
  decide +kernel

end ComplexGrothendieckUB
