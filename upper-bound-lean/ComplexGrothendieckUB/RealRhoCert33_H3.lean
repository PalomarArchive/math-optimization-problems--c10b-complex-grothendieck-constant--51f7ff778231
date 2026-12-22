module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.RealRhoCert31_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH33_3_ok :
    dyRealRhoHornerAux realRhoP33Dy 218 realRhoAlpha33_3 realRhoH33_3 = realRhoH33_4 := by
  decide +kernel

end ComplexGrothendieckUB
