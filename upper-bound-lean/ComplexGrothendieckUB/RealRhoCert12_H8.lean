module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H9

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_8_ok :
    dyRealRhoHornerAux realRhoP12Dy 159 realRhoAlpha12_8 realRhoH12_8 = realRhoH12_9 := by
  decide +kernel

end ComplexGrothendieckUB
