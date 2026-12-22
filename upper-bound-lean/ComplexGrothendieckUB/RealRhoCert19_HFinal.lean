module

public import ComplexGrothendieckUB.RealRhoCert19IntData
import ComplexGrothendieckUB.RealRhoCert18_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable19_final_ok :
    (dyMulSparse 142 realRhoP19Dy realRhoH19_2).map (dyMul dyPi) = realRhoTable19 := by
  decide +kernel

end ComplexGrothendieckUB
