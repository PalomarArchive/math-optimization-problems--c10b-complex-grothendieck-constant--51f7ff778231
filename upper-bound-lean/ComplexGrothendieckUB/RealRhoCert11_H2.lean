module

public import ComplexGrothendieckUB.RealRhoCert11IntData
import ComplexGrothendieckUB.RealRhoCert35_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH11_2_ok :
    dyRealRhoHornerAux realRhoP11Dy 178 realRhoAlpha11_2 realRhoH11_2 = realRhoH11_3 := by
  decide +kernel

end ComplexGrothendieckUB
