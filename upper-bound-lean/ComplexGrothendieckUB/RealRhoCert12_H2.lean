module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H6

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_2_ok :
    dyRealRhoHornerAux realRhoP12Dy 80 realRhoAlpha12_2 realRhoH12_2 = realRhoH12_3 := by
  decide +kernel

end ComplexGrothendieckUB
