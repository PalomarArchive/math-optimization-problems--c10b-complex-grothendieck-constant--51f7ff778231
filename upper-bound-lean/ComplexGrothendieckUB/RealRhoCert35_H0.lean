module

public import ComplexGrothendieckUB.RealRhoCert35IntData
import ComplexGrothendieckUB.RealRhoCert38_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH35_0_ok :
    dyRealRhoHornerAux realRhoP35Dy 1 realRhoAlpha35_0 [realRhoA35K] = realRhoH35_1 := by
  decide +kernel

end ComplexGrothendieckUB
