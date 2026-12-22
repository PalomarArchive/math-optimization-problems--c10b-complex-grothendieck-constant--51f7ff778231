module

public import ComplexGrothendieckUB.RealRhoCert8IntData
import ComplexGrothendieckUB.RealRhoCert8_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH8_2_ok :
    dyRealRhoHornerAux realRhoP8Dy 178 realRhoAlpha8_2 realRhoH8_2 = realRhoH8_3 := by
  decide +kernel

end ComplexGrothendieckUB
