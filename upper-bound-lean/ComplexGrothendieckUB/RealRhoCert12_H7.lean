module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert24IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_7_ok :
    dyRealRhoHornerAux realRhoP12Dy 149 realRhoAlpha12_7 realRhoH12_7 = realRhoH12_8 := by
  decide +kernel

end ComplexGrothendieckUB
