module

public import ComplexGrothendieckUB.RealRhoCert9IntData
import ComplexGrothendieckUB.RealRhoCert7_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH9_1_ok :
    dyRealRhoHornerAux realRhoP9Dy 155 realRhoAlpha9_1 realRhoH9_1 = realRhoH9_2 := by
  decide +kernel

end ComplexGrothendieckUB
