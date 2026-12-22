module

public import ComplexGrothendieckUB.RealRhoCert11IntData
import ComplexGrothendieckUB.RealRhoCert38_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH11_0_ok :
    dyRealRhoHornerAux realRhoP11Dy 1 realRhoAlpha11_0 [realRhoA11K] = realRhoH11_1 := by
  decide +kernel

end ComplexGrothendieckUB
