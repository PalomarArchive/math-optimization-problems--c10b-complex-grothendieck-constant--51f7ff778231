module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert2_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_0_ok :
    dyRealRhoHornerAux realRhoP5Dy 1 realRhoAlpha5_0 [realRhoA5K] = realRhoH5_1 := by
  decide +kernel

end ComplexGrothendieckUB
