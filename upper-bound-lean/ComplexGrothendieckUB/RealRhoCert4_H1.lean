module

public import ComplexGrothendieckUB.RealRhoCert4IntData
import ComplexGrothendieckUB.RealRhoCert7_H7

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH4_1_ok :
    dyRealRhoHornerAux realRhoP4Dy 98 realRhoAlpha4_1 realRhoH4_1 = realRhoH4_2 := by
  decide +kernel

end ComplexGrothendieckUB
