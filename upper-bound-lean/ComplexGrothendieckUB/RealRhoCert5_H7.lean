module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert5_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_7_ok :
    dyRealRhoHornerAux realRhoP5Dy 190 realRhoAlpha5_7 realRhoH5_7 = realRhoH5_8 := by
  decide +kernel

end ComplexGrothendieckUB
