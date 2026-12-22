module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert8_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_8_ok :
    dyRealRhoHornerAux realRhoP7Dy 276 realRhoAlpha7_8 realRhoH7_8 = realRhoH7_9 := by
  decide +kernel

end ComplexGrothendieckUB
