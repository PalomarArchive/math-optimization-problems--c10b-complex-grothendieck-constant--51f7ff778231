module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert3_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_1_ok :
    dyRealRhoHornerAux realRhoP5Dy 72 realRhoAlpha5_1 realRhoH5_1 = realRhoH5_2 := by
  decide +kernel

end ComplexGrothendieckUB
