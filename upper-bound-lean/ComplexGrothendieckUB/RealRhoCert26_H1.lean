module

public import ComplexGrothendieckUB.RealRhoCert26IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH26_1_ok :
    dyRealRhoHornerAux realRhoP26Dy 126 realRhoAlpha26_1 realRhoH26_1 = realRhoH26_2 := by
  decide +kernel

end ComplexGrothendieckUB
