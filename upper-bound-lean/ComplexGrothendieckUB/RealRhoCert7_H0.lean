module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert33_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_0_ok :
    dyRealRhoHornerAux realRhoP7Dy 1 realRhoAlpha7_0 [realRhoA7K] = realRhoH7_1 := by
  decide +kernel

end ComplexGrothendieckUB
