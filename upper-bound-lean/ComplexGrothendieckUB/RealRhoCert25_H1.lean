module

public import ComplexGrothendieckUB.RealRhoCert25IntData
import ComplexGrothendieckUB.RealRhoCert31_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH25_1_ok :
    dyRealRhoHornerAux realRhoP25Dy 126 realRhoAlpha25_1 realRhoH25_1 = realRhoH25_2 := by
  decide +kernel

end ComplexGrothendieckUB
