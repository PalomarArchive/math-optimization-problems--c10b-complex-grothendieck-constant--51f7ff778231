module

public import ComplexGrothendieckUB.RealRhoCert9IntData
import ComplexGrothendieckUB.RealRhoCert19_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH9_4_ok :
    dyRealRhoHornerAux realRhoP9Dy 309 realRhoAlpha9_4 realRhoH9_4 = realRhoH9_5 := by
  decide +kernel

end ComplexGrothendieckUB
