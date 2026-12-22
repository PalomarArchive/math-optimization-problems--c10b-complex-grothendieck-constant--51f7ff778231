module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.RealRhoCert13_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH34_4_ok :
    dyRealRhoHornerAux realRhoP34Dy 252 realRhoAlpha34_4 realRhoH34_4 = realRhoH34_5 := by
  decide +kernel

end ComplexGrothendieckUB
