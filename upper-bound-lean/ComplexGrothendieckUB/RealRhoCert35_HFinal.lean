module

public import ComplexGrothendieckUB.RealRhoCert35IntData
import ComplexGrothendieckUB.RealRhoCert20_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable35_final_ok :
    (dyMulSparse 153 realRhoP35Dy realRhoH35_2).map (dyMul dyPi) = realRhoTable35 := by
  decide +kernel

end ComplexGrothendieckUB
