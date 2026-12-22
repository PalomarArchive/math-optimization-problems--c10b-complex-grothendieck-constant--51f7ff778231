module

public import ComplexGrothendieckUB.RealRhoCert37IntData
import ComplexGrothendieckUB.RealRhoCert11_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH37_0_ok :
    dyRealRhoHornerAux realRhoP37Dy 1 realRhoAlpha37_0 [realRhoA37K] = realRhoH37_1 := by
  decide +kernel

end ComplexGrothendieckUB
