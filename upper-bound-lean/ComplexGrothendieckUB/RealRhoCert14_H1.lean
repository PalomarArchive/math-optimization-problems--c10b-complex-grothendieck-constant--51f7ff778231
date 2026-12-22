module

public import ComplexGrothendieckUB.RealRhoCert14IntData
import ComplexGrothendieckUB.RealRhoCert16_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH14_1_ok :
    dyRealRhoHornerAux realRhoP14Dy 126 realRhoAlpha14_1 realRhoH14_1 = realRhoH14_2 := by
  decide +kernel

end ComplexGrothendieckUB
