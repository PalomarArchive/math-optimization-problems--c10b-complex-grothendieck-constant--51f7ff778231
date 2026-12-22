module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.RealRhoCert42_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH34_1_ok :
    dyRealRhoHornerAux realRhoP34Dy 126 realRhoAlpha34_1 realRhoH34_1 = realRhoH34_2 := by
  decide +kernel

end ComplexGrothendieckUB
