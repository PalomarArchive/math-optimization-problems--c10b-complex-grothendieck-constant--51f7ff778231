module

public import ComplexGrothendieckUB.RealRhoCert14IntData
import ComplexGrothendieckUB.RealRhoCert17_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH14_0_ok :
    dyRealRhoHornerAux realRhoP14Dy 1 realRhoAlpha14_0 [realRhoA14K] = realRhoH14_1 := by
  decide +kernel

end ComplexGrothendieckUB
