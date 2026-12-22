module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.RealRhoCert27_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH38_1_ok :
    dyRealRhoHornerAux realRhoP38Dy 126 realRhoAlpha38_1 realRhoH38_1 = realRhoH38_2 := by
  decide +kernel

end ComplexGrothendieckUB
