module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH38_0_ok :
    dyRealRhoHornerAux realRhoP38Dy 1 realRhoAlpha38_0 [realRhoA38K] = realRhoH38_1 := by
  decide +kernel

end ComplexGrothendieckUB
