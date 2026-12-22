module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.RealRhoCert25_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH31_1_ok :
    dyRealRhoHornerAux realRhoP31Dy 126 realRhoAlpha31_1 realRhoH31_1 = realRhoH31_2 := by
  decide +kernel

end ComplexGrothendieckUB
