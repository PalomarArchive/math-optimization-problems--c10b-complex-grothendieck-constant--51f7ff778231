module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert7_H10

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_4_ok :
    dyRealRhoHornerAux realRhoP7Dy 195 realRhoAlpha7_4 realRhoH7_4 = realRhoH7_5 := by
  decide +kernel

end ComplexGrothendieckUB
