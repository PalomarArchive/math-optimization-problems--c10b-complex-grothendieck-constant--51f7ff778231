module

public import ComplexGrothendieckUB.RealRhoCert6IntData
import ComplexGrothendieckUB.RealRhoCert5_H8

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_2_ok :
    dyRealRhoHornerAux realRhoP6Dy 102 realRhoAlpha6_2 realRhoH6_2 = realRhoH6_3 := by
  decide +kernel

end ComplexGrothendieckUB
