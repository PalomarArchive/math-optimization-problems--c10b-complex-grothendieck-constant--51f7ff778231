module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert8_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_3_ok :
    dyRealRhoHornerAux realRhoP7Dy 169 realRhoAlpha7_3 realRhoH7_3 = realRhoH7_4 := by
  decide +kernel

end ComplexGrothendieckUB
