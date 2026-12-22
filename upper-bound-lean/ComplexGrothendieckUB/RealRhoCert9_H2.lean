module

public import ComplexGrothendieckUB.RealRhoCert9IntData
import ComplexGrothendieckUB.RealRhoCert7_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH9_2_ok :
    dyRealRhoHornerAux realRhoP9Dy 219 realRhoAlpha9_2 realRhoH9_2 = realRhoH9_3 := by
  decide +kernel

end ComplexGrothendieckUB
