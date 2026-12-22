module

public import ComplexGrothendieckUB.RealRhoCert12IntData
import ComplexGrothendieckUB.RealRhoCert28IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH12_9_ok :
    dyRealRhoHornerAux realRhoP12Dy 168 realRhoAlpha12_9 realRhoH12_9 = realRhoH12_10 := by
  decide +kernel

end ComplexGrothendieckUB
