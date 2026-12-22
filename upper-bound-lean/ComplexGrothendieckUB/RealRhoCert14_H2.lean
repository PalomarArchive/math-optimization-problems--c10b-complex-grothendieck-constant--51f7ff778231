module

public import ComplexGrothendieckUB.RealRhoCert14IntData
import ComplexGrothendieckUB.RealRhoCert7_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH14_2_ok :
    dyRealRhoHornerAux realRhoP14Dy 178 realRhoAlpha14_2 realRhoH14_2 = realRhoH14_3 := by
  decide +kernel

end ComplexGrothendieckUB
