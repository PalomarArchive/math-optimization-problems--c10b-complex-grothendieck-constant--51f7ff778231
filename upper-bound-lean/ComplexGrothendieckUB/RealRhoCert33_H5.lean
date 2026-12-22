module

public import ComplexGrothendieckUB.RealRhoCert33IntData
import ComplexGrothendieckUB.RealRhoCert38_H5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH33_5_ok :
    dyRealRhoHornerAux realRhoP33Dy 282 realRhoAlpha33_5 realRhoH33_5 = realRhoH33_6 := by
  decide +kernel

end ComplexGrothendieckUB
