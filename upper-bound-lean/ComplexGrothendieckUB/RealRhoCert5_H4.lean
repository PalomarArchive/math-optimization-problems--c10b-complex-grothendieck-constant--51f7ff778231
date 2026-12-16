module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert5_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_4_ok :
    dyRealRhoHornerAux realRhoP5Dy 144 realRhoAlpha5_4 realRhoH5_4 = realRhoH5_5 := by
  decide +kernel

end ComplexGrothendieckUB
