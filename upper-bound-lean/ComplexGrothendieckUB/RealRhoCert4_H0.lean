module

public import ComplexGrothendieckUB.RealRhoCert4IntData
import ComplexGrothendieckUB.RealRhoCert7_H6

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH4_0_ok :
    dyRealRhoHornerAux realRhoP4Dy 1 realRhoAlpha4_0 [realRhoA4K] = realRhoH4_1 := by
  decide +kernel

end ComplexGrothendieckUB
