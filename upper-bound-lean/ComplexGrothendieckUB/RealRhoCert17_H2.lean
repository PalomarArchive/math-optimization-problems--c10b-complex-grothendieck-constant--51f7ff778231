module

public import ComplexGrothendieckUB.RealRhoCert17IntData
import ComplexGrothendieckUB.RealRhoCert7_H8

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH17_2_ok :
    dyRealRhoHornerAux realRhoP17Dy 178 realRhoAlpha17_2 realRhoH17_2 = realRhoH17_3 := by
  decide +kernel

end ComplexGrothendieckUB
