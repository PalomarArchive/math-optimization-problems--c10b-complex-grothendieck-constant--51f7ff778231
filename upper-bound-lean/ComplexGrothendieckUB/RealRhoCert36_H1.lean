module

public import ComplexGrothendieckUB.RealRhoCert36IntData
import ComplexGrothendieckUB.RealRhoCert13_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH36_1_ok :
    dyRealRhoHornerAux realRhoP36Dy 126 realRhoAlpha36_1 realRhoH36_1 = realRhoH36_2 := by
  decide +kernel

end ComplexGrothendieckUB
