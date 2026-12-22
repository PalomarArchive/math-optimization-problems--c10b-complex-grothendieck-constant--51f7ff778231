module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert18IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_5_ok :
    dyRealRhoHornerAux realRhoP12Dy 126 realRhoAlpha12_5 realRhoH12_5 = realRhoH12_6 := by
  decide +kernel

end ComplexGrothendieckUB
