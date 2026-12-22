module

public import ComplexGrothendieckUB.RealRhoCert31IntData
import ComplexGrothendieckUB.RealRhoCert35_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH31_5_ok :
    dyRealRhoHornerAux realRhoP31Dy 282 realRhoAlpha31_5 realRhoH31_5 = realRhoH31_6 := by
  decide +kernel

end ComplexGrothendieckUB
