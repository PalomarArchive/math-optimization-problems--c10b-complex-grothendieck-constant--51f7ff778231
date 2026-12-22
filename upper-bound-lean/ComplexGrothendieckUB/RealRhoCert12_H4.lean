module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert12_H5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_4_ok :
    dyRealRhoHornerAux realRhoP12Dy 113 realRhoAlpha12_4 realRhoH12_4 = realRhoH12_5 := by
  decide +kernel

end ComplexGrothendieckUB
