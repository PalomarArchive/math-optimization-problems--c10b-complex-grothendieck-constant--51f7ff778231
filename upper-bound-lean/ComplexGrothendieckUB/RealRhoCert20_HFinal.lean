module

public import ComplexGrothendieckUB.RealRhoCert20IntData
import ComplexGrothendieckUB.RealRhoCert33_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable20_final_ok :
    (dyMulSparse 169 realRhoP20Dy realRhoH20_2).map (dyMul dyPi) = realRhoTable20 := by
  decide +kernel

end ComplexGrothendieckUB
