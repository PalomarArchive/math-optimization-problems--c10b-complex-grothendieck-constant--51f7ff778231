module

public import ComplexGrothendieckUB.RealRhoCert16IntData
import ComplexGrothendieckUB.RealRhoCert13_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH16_1_ok :
    dyRealRhoHornerAux realRhoP16Dy 126 realRhoAlpha16_1 realRhoH16_1 = realRhoH16_2 := by
  decide +kernel

end ComplexGrothendieckUB
