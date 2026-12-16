module

public import ComplexGrothendieckUB.RealRhoCert6IntData
import ComplexGrothendieckUB.RealRhoCert5_H9

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_3_ok :
    dyRealRhoHornerAux realRhoP6Dy 125 realRhoAlpha6_3 realRhoH6_3 = realRhoH6_4 := by
  decide +kernel

end ComplexGrothendieckUB
