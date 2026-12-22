module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_1_ok :
    dyRealRhoHornerAux realRhoP12Dy 57 realRhoAlpha12_1 realRhoH12_1 = realRhoH12_2 := by
  decide +kernel

end ComplexGrothendieckUB
