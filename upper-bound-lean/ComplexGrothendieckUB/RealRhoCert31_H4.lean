module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.RealRhoCert17_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH31_4_ok :
    dyRealRhoHornerAux realRhoP31Dy 252 realRhoAlpha31_4 realRhoH31_4 = realRhoH31_5 := by
  decide +kernel

end ComplexGrothendieckUB
