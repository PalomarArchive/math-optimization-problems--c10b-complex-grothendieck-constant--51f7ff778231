module

public import ComplexGrothendieckUB.RealRhoCert21IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH21_1_ok :
    dyRealRhoHornerAux realRhoP21Dy 126 realRhoAlpha21_1 realRhoH21_1 = realRhoH21_2 := by
  decide +kernel

end ComplexGrothendieckUB
