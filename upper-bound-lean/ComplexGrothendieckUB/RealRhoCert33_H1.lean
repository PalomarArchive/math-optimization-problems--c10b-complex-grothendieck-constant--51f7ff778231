module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.RealRhoCert37_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH33_1_ok :
    dyRealRhoHornerAux realRhoP33Dy 126 realRhoAlpha33_1 realRhoH33_1 = realRhoH33_2 := by
  decide +kernel

end ComplexGrothendieckUB
