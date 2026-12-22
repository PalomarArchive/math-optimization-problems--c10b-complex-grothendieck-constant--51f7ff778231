module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.RealRhoCert33_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH34_3_ok :
    dyRealRhoHornerAux realRhoP34Dy 218 realRhoAlpha34_3 realRhoH34_3 = realRhoH34_4 := by
  decide +kernel

end ComplexGrothendieckUB
