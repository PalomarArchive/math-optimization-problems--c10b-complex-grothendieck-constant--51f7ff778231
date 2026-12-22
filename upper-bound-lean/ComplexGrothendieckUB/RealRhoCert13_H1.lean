module

public import ComplexGrothendieckUB.RealRhoCert13IntData
import ComplexGrothendieckUB.RealRhoCert14_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH13_1_ok :
    dyRealRhoHornerAux realRhoP13Dy 126 realRhoAlpha13_1 realRhoH13_1 = realRhoH13_2 := by
  decide +kernel

end ComplexGrothendieckUB
