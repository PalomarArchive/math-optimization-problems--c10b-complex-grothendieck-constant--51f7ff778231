module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_10_ok :
    dyRealRhoHornerAux realRhoP12Dy 177 realRhoAlpha12_10 realRhoH12_10 = realRhoH12_11 := by
  decide +kernel

end ComplexGrothendieckUB
