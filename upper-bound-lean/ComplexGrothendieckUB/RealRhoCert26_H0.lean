module

public import ComplexGrothendieckUB.RealRhoCert26IntData
import ComplexGrothendieckUB.RealRhoCert21_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH26_0_ok :
    dyRealRhoHornerAux realRhoP26Dy 1 realRhoAlpha26_0 [realRhoA26K] = realRhoH26_1 := by
  decide +kernel

end ComplexGrothendieckUB
