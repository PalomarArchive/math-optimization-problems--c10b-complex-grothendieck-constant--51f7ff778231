module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.RealRhoCert30_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH31_2_ok :
    dyRealRhoHornerAux realRhoP31Dy 178 realRhoAlpha31_2 realRhoH31_2 = realRhoH31_3 := by
  decide +kernel

end ComplexGrothendieckUB
