module

public import ComplexGrothendieckUB.RealRhoCert13IntData
import ComplexGrothendieckUB.RealRhoCert32_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH13_3_ok :
    dyRealRhoHornerAux realRhoP13Dy 218 realRhoAlpha13_3 realRhoH13_3 = realRhoH13_4 := by
  decide +kernel

end ComplexGrothendieckUB
