module

public import ComplexGrothendieckUB.RealRhoCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2G1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH2_1_ok :
    dyRealRhoHornerAux realRhoP2Dy 72 realRhoAlpha2_1 realRhoH2_1 = realRhoH2_2 := by
  decide +kernel

end ComplexGrothendieckUB
