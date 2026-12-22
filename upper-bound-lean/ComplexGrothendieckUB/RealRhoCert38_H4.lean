module

public import ComplexGrothendieckUB.RealRhoCert38IntData
import ComplexGrothendieckUB.RealRhoCert27_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH38_4_ok :
    dyRealRhoHornerAux realRhoP38Dy 252 realRhoAlpha38_4 realRhoH38_4 = realRhoH38_5 := by
  decide +kernel

end ComplexGrothendieckUB
