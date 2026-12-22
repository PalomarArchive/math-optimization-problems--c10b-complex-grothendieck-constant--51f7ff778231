module

public import ComplexGrothendieckUB.RealRhoCert21IntData
import ComplexGrothendieckUB.RealRhoCert22_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH21_0_ok :
    dyRealRhoHornerAux realRhoP21Dy 1 realRhoAlpha21_0 [realRhoA21K] = realRhoH21_1 := by
  decide +kernel

end ComplexGrothendieckUB
