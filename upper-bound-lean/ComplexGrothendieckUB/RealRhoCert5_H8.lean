module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert5_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_8_ok :
    dyRealRhoHornerAux realRhoP5Dy 203 realRhoAlpha5_8 realRhoH5_8 = realRhoH5_9 := by
  decide +kernel

end ComplexGrothendieckUB
