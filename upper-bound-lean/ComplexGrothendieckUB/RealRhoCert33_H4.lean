module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.RealRhoCert14_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH33_4_ok :
    dyRealRhoHornerAux realRhoP33Dy 252 realRhoAlpha33_4 realRhoH33_4 = realRhoH33_5 := by
  decide +kernel

end ComplexGrothendieckUB
