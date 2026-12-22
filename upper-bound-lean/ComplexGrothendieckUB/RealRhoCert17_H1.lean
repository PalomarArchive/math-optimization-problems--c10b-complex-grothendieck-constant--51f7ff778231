module

public import ComplexGrothendieckUB.RealRhoCert17IntData
import ComplexGrothendieckUB.RealRhoCert10_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH17_1_ok :
    dyRealRhoHornerAux realRhoP17Dy 126 realRhoAlpha17_1 realRhoH17_1 = realRhoH17_2 := by
  decide +kernel

end ComplexGrothendieckUB
