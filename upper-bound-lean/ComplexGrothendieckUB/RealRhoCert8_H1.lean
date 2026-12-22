module

public import ComplexGrothendieckUB.RealRhoCert8IntData
import ComplexGrothendieckUB.RealRhoCert4_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH8_1_ok :
    dyRealRhoHornerAux realRhoP8Dy 126 realRhoAlpha8_1 realRhoH8_1 = realRhoH8_2 := by
  decide +kernel

end ComplexGrothendieckUB
