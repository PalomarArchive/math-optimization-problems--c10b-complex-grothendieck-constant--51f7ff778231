module

public import ComplexGrothendieckUB.RealRhoCert24IntData
import ComplexGrothendieckUB.RealRhoCert14_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH24_1_ok :
    dyRealRhoHornerAux realRhoP24Dy 126 realRhoAlpha24_1 realRhoH24_1 = realRhoH24_2 := by
  decide +kernel

end ComplexGrothendieckUB
