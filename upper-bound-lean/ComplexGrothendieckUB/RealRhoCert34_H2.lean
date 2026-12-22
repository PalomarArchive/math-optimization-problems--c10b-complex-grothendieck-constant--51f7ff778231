module

public import ComplexGrothendieckUB.RealRhoCert34IntData
import ComplexGrothendieckUB.RealRhoCert18_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH34_2_ok :
    dyRealRhoHornerAux realRhoP34Dy 178 realRhoAlpha34_2 realRhoH34_2 = realRhoH34_3 := by
  decide +kernel

end ComplexGrothendieckUB
