module

public import ComplexGrothendieckUB.RealRhoCert9IntData
import ComplexGrothendieckUB.RealRhoCert9_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH9_3_ok :
    dyRealRhoHornerAux realRhoP9Dy 268 realRhoAlpha9_3 realRhoH9_3 = realRhoH9_4 := by
  decide +kernel

end ComplexGrothendieckUB
