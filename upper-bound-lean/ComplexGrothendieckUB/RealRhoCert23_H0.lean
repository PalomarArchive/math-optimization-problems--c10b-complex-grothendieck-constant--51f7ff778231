module

public import ComplexGrothendieckUB.RealRhoCert23IntData
import ComplexGrothendieckUB.RealRhoCert11_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH23_0_ok :
    dyRealRhoHornerAux realRhoP23Dy 1 realRhoAlpha23_0 [realRhoA23K] = realRhoH23_1 := by
  decide +kernel

end ComplexGrothendieckUB
