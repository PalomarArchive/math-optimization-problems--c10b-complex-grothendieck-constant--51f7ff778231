module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH33_2_ok :
    dyRealRhoHornerAux realRhoP33Dy 178 realRhoAlpha33_2 realRhoH33_2 = realRhoH33_3 := by
  decide +kernel

end ComplexGrothendieckUB
