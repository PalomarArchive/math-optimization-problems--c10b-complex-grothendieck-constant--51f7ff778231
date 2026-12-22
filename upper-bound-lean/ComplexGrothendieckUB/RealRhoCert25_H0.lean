module

public import ComplexGrothendieckUB.RealRhoCert25IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH25_0_ok :
    dyRealRhoHornerAux realRhoP25Dy 1 realRhoAlpha25_0 [realRhoA25K] = realRhoH25_1 := by
  decide +kernel

end ComplexGrothendieckUB
