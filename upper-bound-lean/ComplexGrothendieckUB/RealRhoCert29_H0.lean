module

public import ComplexGrothendieckUB.RealRhoCert29IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH29_0_ok :
    dyRealRhoHornerAux realRhoP29Dy 1 realRhoAlpha29_0 [realRhoA29K] = realRhoH29_1 := by
  decide +kernel

end ComplexGrothendieckUB
