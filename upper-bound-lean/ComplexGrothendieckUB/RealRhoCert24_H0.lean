module

public import ComplexGrothendieckUB.RealRhoCert24IntData
import ComplexGrothendieckUB.RealRhoCert14_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH24_0_ok :
    dyRealRhoHornerAux realRhoP24Dy 1 realRhoAlpha24_0 [realRhoA24K] = realRhoH24_1 := by
  decide +kernel

end ComplexGrothendieckUB
