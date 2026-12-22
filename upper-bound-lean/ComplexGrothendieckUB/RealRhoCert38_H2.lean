module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.RealRhoCert33_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH38_2_ok :
    dyRealRhoHornerAux realRhoP38Dy 178 realRhoAlpha38_2 realRhoH38_2 = realRhoH38_3 := by
  decide +kernel

end ComplexGrothendieckUB
