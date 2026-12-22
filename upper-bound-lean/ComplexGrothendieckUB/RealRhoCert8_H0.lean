module

public import ComplexGrothendieckUB.RealRhoCert8IntData
import ComplexGrothendieckUB.RealRhoCert4_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH8_0_ok :
    dyRealRhoHornerAux realRhoP8Dy 1 realRhoAlpha8_0 [realRhoA8K] = realRhoH8_1 := by
  decide +kernel

end ComplexGrothendieckUB
