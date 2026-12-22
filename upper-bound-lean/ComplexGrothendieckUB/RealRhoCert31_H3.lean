module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.RealRhoCert31_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH31_3_ok :
    dyRealRhoHornerAux realRhoP31Dy 218 realRhoAlpha31_3 realRhoH31_3 = realRhoH31_4 := by
  decide +kernel

end ComplexGrothendieckUB
