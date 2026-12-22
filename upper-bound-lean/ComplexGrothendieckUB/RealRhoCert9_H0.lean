module

public import ComplexGrothendieckUB.RealRhoCert9IntData
import ComplexGrothendieckUB.RealRhoCert7_H11

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH9_0_ok :
    dyRealRhoHornerAux realRhoP9Dy 1 realRhoAlpha9_0 [realRhoA9K] = realRhoH9_1 := by
  decide +kernel

end ComplexGrothendieckUB
