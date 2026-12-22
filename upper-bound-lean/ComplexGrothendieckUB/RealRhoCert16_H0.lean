module

public import ComplexGrothendieckUB.RealRhoCert16IntData
import ComplexGrothendieckUB.RealRhoCert10_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH16_0_ok :
    dyRealRhoHornerAux realRhoP16Dy 1 realRhoAlpha16_0 [realRhoA16K] = realRhoH16_1 := by
  decide +kernel

end ComplexGrothendieckUB
