module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H8

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_0_ok :
    dyRealRhoHornerAux realRhoP12Dy 1 realRhoAlpha12_0 [realRhoA12K] = realRhoH12_1 := by
  decide +kernel

end ComplexGrothendieckUB
