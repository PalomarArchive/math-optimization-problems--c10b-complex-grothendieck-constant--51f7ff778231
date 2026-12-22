module

public import ComplexGrothendieckUB.RealRhoCert11IntData
import ComplexGrothendieckUB.RealRhoCert17_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH11_1_ok :
    dyRealRhoHornerAux realRhoP11Dy 126 realRhoAlpha11_1 realRhoH11_1 = realRhoH11_2 := by
  decide +kernel

end ComplexGrothendieckUB
