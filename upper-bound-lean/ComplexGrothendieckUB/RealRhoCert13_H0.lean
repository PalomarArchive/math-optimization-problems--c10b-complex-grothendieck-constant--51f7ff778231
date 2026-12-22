module

public import ComplexGrothendieckUB.RealRhoCert13IntData
import ComplexGrothendieckUB.RealRhoCert16_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH13_0_ok :
    dyRealRhoHornerAux realRhoP13Dy 1 realRhoAlpha13_0 [realRhoA13K] = realRhoH13_1 := by
  decide +kernel

end ComplexGrothendieckUB
