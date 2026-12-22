module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H7

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_3_ok :
    dyRealRhoHornerAux realRhoP12Dy 98 realRhoAlpha12_3 realRhoH12_3 = realRhoH12_4 := by
  decide +kernel

end ComplexGrothendieckUB
