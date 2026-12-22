module

public import ComplexGrothendieckUB.RealRhoCert14IntData
import ComplexGrothendieckUB.RealRhoCert21_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH14_3_ok :
    dyRealRhoHornerAux realRhoP14Dy 218 realRhoAlpha14_3 realRhoH14_3 = realRhoH14_4 := by
  decide +kernel

end ComplexGrothendieckUB
