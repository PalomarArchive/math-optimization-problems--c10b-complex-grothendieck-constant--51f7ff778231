module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH33_0_ok :
    dyRealRhoHornerAux realRhoP33Dy 1 realRhoAlpha33_0 [realRhoA33K] = realRhoH33_1 := by
  decide +kernel

end ComplexGrothendieckUB
