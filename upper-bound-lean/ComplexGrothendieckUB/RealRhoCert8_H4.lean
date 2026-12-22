module

public import ComplexGrothendieckUB.RealRhoCert8IntData
import ComplexGrothendieckUB.RealRhoCert36_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH8_4_ok :
    dyRealRhoHornerAux realRhoP8Dy 252 realRhoAlpha8_4 realRhoH8_4 = realRhoH8_5 := by
  decide +kernel

end ComplexGrothendieckUB
