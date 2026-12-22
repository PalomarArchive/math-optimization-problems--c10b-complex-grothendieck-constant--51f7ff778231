module

public import ComplexGrothendieckUB.RealRhoCert35IntData
import ComplexGrothendieckUB.RealRhoCert16_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH35_1_ok :
    dyRealRhoHornerAux realRhoP35Dy 126 realRhoAlpha35_1 realRhoH35_1 = realRhoH35_2 := by
  decide +kernel

end ComplexGrothendieckUB
