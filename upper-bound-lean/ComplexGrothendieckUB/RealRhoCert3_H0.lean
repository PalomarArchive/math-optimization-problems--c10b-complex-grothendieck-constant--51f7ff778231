module

public import ComplexGrothendieckUB.RealRhoCert3IntData
import ComplexGrothendieckUB.ZeroQuadCert2G1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH3_0_ok :
    dyRealRhoHornerAux realRhoP3Dy 1 realRhoAlpha3_0 [realRhoA3K] = realRhoH3_1 := by
  decide +kernel

end ComplexGrothendieckUB
