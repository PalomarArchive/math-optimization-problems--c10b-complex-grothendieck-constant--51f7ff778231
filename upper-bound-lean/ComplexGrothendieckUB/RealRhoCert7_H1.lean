module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert9_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_1_ok :
    dyRealRhoHornerAux realRhoP7Dy 98 realRhoAlpha7_1 realRhoH7_1 = realRhoH7_2 := by
  decide +kernel

end ComplexGrothendieckUB
