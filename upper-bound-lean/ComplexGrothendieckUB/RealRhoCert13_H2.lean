module

public import ComplexGrothendieckUB.RealRhoCert13IntData
import ComplexGrothendieckUB.RealRhoCert9_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH13_2_ok :
    dyRealRhoHornerAux realRhoP13Dy 178 realRhoAlpha13_2 realRhoH13_2 = realRhoH13_3 := by
  decide +kernel

end ComplexGrothendieckUB
