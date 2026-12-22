module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert8_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_11_ok :
    dyRealRhoHornerAux realRhoP7Dy 323 realRhoAlpha7_11 realRhoH7_11 = realRhoH7_12 := by
  decide +kernel

end ComplexGrothendieckUB
