module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert33_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH42_0_ok :
    dyRealRhoHornerAux realRhoP42Dy 1 realRhoAlpha42_0 [realRhoA42K] = realRhoH42_1 := by
  decide +kernel

end ComplexGrothendieckUB
