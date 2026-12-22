module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert9_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_12_ok :
    dyRealRhoHornerAux realRhoP7Dy 337 realRhoAlpha7_12 realRhoH7_12 = realRhoH7_13 := by
  decide +kernel

end ComplexGrothendieckUB
