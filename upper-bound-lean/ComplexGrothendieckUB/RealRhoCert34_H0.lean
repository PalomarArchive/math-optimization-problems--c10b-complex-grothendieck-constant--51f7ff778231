module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH34_0_ok :
    dyRealRhoHornerAux realRhoP34Dy 1 realRhoAlpha34_0 [realRhoA34K] = realRhoH34_1 := by
  decide +kernel

end ComplexGrothendieckUB
