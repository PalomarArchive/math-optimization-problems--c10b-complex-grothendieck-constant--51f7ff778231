module

public import ComplexGrothendieckUB.RealRhoCert6IntData
import ComplexGrothendieckUB.RealRhoCert5_H6

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_0_ok :
    dyRealRhoHornerAux realRhoP6Dy 1 realRhoAlpha6_0 [realRhoA6K] = realRhoH6_1 := by
  decide +kernel

end ComplexGrothendieckUB
