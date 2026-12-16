module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert3_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_3_ok :
    dyRealRhoHornerAux realRhoP5Dy 125 realRhoAlpha5_3 realRhoH5_3 = realRhoH5_4 := by
  decide +kernel

end ComplexGrothendieckUB
