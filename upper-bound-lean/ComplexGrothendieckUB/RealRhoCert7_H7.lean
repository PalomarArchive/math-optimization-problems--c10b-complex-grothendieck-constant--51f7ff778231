module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert7_H9

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_7_ok :
    dyRealRhoHornerAux realRhoP7Dy 258 realRhoAlpha7_7 realRhoH7_7 = realRhoH7_8 := by
  decide +kernel

end ComplexGrothendieckUB
