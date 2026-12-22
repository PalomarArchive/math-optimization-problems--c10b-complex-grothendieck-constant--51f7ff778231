module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.RealRhoCert12_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable38_final_ok :
    (dyMulSparse 299 realRhoP38Dy realRhoH38_6).map (dyMul dyPi) = realRhoTable38 := by
  decide +kernel

end ComplexGrothendieckUB
