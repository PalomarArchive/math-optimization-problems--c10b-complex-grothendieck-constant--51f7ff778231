module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert7_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_2_ok :
    dyRealRhoHornerAux realRhoP7Dy 138 realRhoAlpha7_2 realRhoH7_2 = realRhoH7_3 := by
  decide +kernel

end ComplexGrothendieckUB
