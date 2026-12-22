module

public import ComplexGrothendieckUB.RealRhoCert16IntData
import ComplexGrothendieckUB.RealRhoCert22_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH16_2_ok :
    dyRealRhoHornerAux realRhoP16Dy 178 realRhoAlpha16_2 realRhoH16_2 = realRhoH16_3 := by
  decide +kernel

end ComplexGrothendieckUB
