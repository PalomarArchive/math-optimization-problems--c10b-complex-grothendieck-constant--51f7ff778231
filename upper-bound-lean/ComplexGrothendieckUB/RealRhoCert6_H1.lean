module

public import ComplexGrothendieckUB.RealRhoCert6IntData
import ComplexGrothendieckUB.RealRhoCert5_H7

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_1_ok :
    dyRealRhoHornerAux realRhoP6Dy 72 realRhoAlpha6_1 realRhoH6_1 = realRhoH6_2 := by
  decide +kernel

end ComplexGrothendieckUB
