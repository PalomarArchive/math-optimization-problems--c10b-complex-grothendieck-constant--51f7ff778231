module

public import ComplexGrothendieckUB.RealRhoCert37IntData
import ComplexGrothendieckUB.RealRhoCert36_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH37_1_ok :
    dyRealRhoHornerAux realRhoP37Dy 126 realRhoAlpha37_1 realRhoH37_1 = realRhoH37_2 := by
  decide +kernel

end ComplexGrothendieckUB
