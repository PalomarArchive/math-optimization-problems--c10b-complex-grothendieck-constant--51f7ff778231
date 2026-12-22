module

public import ComplexGrothendieckUB.RealRhoCert23IntData
import ComplexGrothendieckUB.RealRhoCert24_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH23_1_ok :
    dyRealRhoHornerAux realRhoP23Dy 126 realRhoAlpha23_1 realRhoH23_1 = realRhoH23_2 := by
  decide +kernel

end ComplexGrothendieckUB
