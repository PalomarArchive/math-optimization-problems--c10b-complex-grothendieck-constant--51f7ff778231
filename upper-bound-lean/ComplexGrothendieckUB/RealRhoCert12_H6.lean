module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert21IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_6_ok :
    dyRealRhoHornerAux realRhoP12Dy 138 realRhoAlpha12_6 realRhoH12_6 = realRhoH12_7 := by
  decide +kernel

end ComplexGrothendieckUB
