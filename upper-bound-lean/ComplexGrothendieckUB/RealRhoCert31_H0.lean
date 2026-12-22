module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH31_0_ok :
    dyRealRhoHornerAux realRhoP31Dy 1 realRhoAlpha31_0 [realRhoA31K] = realRhoH31_1 := by
  decide +kernel

end ComplexGrothendieckUB
