module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.RealRhoCert42_H5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH34_5_ok :
    dyRealRhoHornerAux realRhoP34Dy 282 realRhoAlpha34_5 realRhoH34_5 = realRhoH34_6 := by
  decide +kernel

end ComplexGrothendieckUB
