module

public import ComplexGrothendieckUB.RealRhoCert17IntData
import ComplexGrothendieckUB.RealRhoCert32_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH17_0_ok :
    dyRealRhoHornerAux realRhoP17Dy 1 realRhoAlpha17_0 [realRhoA17K] = realRhoH17_1 := by
  decide +kernel

end ComplexGrothendieckUB
