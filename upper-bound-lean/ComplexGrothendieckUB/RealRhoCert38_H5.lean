module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.RealRhoCert29_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH38_5_ok :
    dyRealRhoHornerAux realRhoP38Dy 282 realRhoAlpha38_5 realRhoH38_5 = realRhoH38_6 := by
  decide +kernel

end ComplexGrothendieckUB
