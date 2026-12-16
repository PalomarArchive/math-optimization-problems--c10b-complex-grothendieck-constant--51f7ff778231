module

public import ComplexGrothendieckUB.RealRhoCert5IntData
import ComplexGrothendieckUB.RealRhoCert5_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_5_ok :
    dyRealRhoHornerAux realRhoP5Dy 161 realRhoAlpha5_5 realRhoH5_5 = realRhoH5_6 := by
  decide +kernel

end ComplexGrothendieckUB
