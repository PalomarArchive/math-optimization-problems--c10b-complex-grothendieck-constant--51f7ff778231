module

public import ComplexGrothendieckUB.RealRhoCert18IntData
import ComplexGrothendieckUB.RealRhoCert28_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable18_final_ok :
    (dyMulSparse 160 realRhoP18Dy realRhoH18_2).map (dyMul dyPi) = realRhoTable18 := by
  decide +kernel

end ComplexGrothendieckUB
