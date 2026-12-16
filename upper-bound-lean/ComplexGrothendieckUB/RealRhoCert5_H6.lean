module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert5_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_6_ok :
    dyRealRhoHornerAux realRhoP5Dy 176 realRhoAlpha5_6 realRhoH5_6 = realRhoH5_7 := by
  decide +kernel

end ComplexGrothendieckUB
