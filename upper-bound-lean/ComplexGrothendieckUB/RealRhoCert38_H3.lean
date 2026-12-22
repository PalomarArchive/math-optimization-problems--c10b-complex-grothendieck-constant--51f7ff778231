module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.RealRhoCert34_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH38_3_ok :
    dyRealRhoHornerAux realRhoP38Dy 218 realRhoAlpha38_3 realRhoH38_3 = realRhoH38_4 := by
  decide +kernel

end ComplexGrothendieckUB
