module

public import ComplexGrothendieckUB.RealRhoCert8IntData
import ComplexGrothendieckUB.RealRhoCert12_H10

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH8_3_ok :
    dyRealRhoHornerAux realRhoP8Dy 218 realRhoAlpha8_3 realRhoH8_3 = realRhoH8_4 := by
  decide +kernel

end ComplexGrothendieckUB
