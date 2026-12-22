module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert31_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_13_ok :
    dyRealRhoHornerAux realRhoP7Dy 350 realRhoAlpha7_13 realRhoH7_13 = realRhoH7_14 := by
  decide +kernel

end ComplexGrothendieckUB
